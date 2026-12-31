import Panini.Whole.Pass
import Panini.Certified.ActionRelations
import Panini.Certified.Numerals
import Panini.Certified.PronounScope
import Panini.Derivation.Markers
import Panini.Derivation.HanNouns
import Panini.Batch.B104

/-!
# From the aggregate of 3.3.86 to its completing member

Which of the three reduced han stems can serve as a non-numeral base
of ordinal ḍaṭ? HanNouns already builds the primary nominatives. Here
the primary view gives the genitive support in isolation. The other
view tests the actual primary stem in a supplied connected analysis
and produces the completing member's own case forms. Whole.Ordinal
treats cardinal hosts with bare or suffix-augmented ḍaṭ. Here the
augment belongs to the *stem* and it is the special provision itself
that warrants ḍaṭ where the ordinary numeral grant fails.

Scope is a simple lexical root with one analysed preverb, no other
support, complete facts for the relevant sense, and dimensions in
common units with zero denoting missing evidence. Only the special ap
formations in 86–87 enter. Use the normalized homorganic spelling from
HanNouns as the lemma key, without claiming an order of tripādī
operations before derivation. All three are non-numerals. Assume the
first eligible nominal, the selected derivative branch, ordinary
masculine agreement, unaccented internal contact and a word at pause.
The external number is independent of the number of members in the
group. Omit other kṛt readings (including ghañ), analytic paraphrases,
other named bases, feminine forms and external sandhi.

Kāśikā and Nyāsa on the two paired senses and the equal dimensions
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.87.htm
Kāśikā and Nyāsa on the genitive, completion versus physical filling,
and the implied grant for saṅgha. Bālamanoramā identifies the k marker
and the u of tithuk used for pronunciation. The example is saṅghatithaḥ.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.48.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.52.htm
For the final position and regular marker treatment see Kāśikā
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.46.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.7.htm
-/

namespace Panini.Whole.MassName

open Certified Batch Grammar Derivation
open B063 (Case Count)
open B008 (Phone oral)

inductive Pre where
  | sam | ud | ni
  deriving DecidableEq

def particle : Pre → ActionRelations.Left
  | .sam => .sam
  | .ud => .ud
  | .ni => .ni

inductive View where
  | support
  | member (source : Case) (sense : Numerals.Completion) (outer : Case)
  deriving DecidableEq

def row : View → Case
  | .support => .gen
  | .member _ _ c => c

structure Input where
  pre : Pre
  key : String := "han"
  sounds : String := "han"
  role : ActionRelations.Sense
  facts : List ActionRelations.Fact := []
  height : Nat := 0
  breadth : Nat := 0
  view : View := .support
  number : Count := .sg

/-- The independent lexical conditions do not mention a proposed affix
or the spelling of the final word. -/
def Reading (x : Input) :=
  x.key = "han" ∧ x.sounds = "han" ∧
  ((x.pre = .sam ∧ x.role = .action ∧ .aggregate ∈ x.facts) ∨
   (x.pre = .ud ∧ x.role = .object ∧ .praised ∈ x.facts) ∨
   (x.pre = .ni ∧ x.role = .object ∧
      ∃ n, x.height = n+1 ∧ x.breadth = n+1))

def Eligible (p : Pre) : View → Prop
  | .support => True
  | .member s m _ => p = .sam ∧ s = .gen ∧ m = .completesCount

def Domain (x : Input) := Reading x ∧ Eligible x.pre x.view

def lemma : Pre → String
  | .sam => "saṅgha"
  | .ud => "udgha"
  | .ni => "nigha"

def query (x : Input) : ActionRelations.Query :=
  let u : ActionRelations.Input :=
    { key := x.key, sounds := x.sounds, left.chain := [particle x.pre],
      sense := x.role, facts := x.facts, height := x.height, breadth := x.breadth }
  ⟨u,u.left,ActionRelations.cut u.sounds,ActionRelations.add .ap⟩

def permitted (x : Input) :=
  ActionRelations.reducedHan ActionRelations.aggregateTest (query x) ||
  ActionRelations.reducedHan ActionRelations.equalExtentTest (query x)

theorem permitted_iff (x : Input) : permitted x = true ↔ Reading x := by
  rw [permitted,Bool.or_eq_true,ActionRelations.exactAggregate.iff_spec,
    ActionRelations.exactEqualExtent.iff_spec]
  by_cases h : x.sounds = "han"
  · cases p : x.pre <;>
      simp [ActionRelations.AggregateReading,ActionRelations.EqualExtentReading,
        ActionRelations.Han,ActionRelations.Result,query,Reading,p,particle,h,
        show ActionRelations.cut "han" = "gh" from rfl]
  · simp [ActionRelations.AggregateReading,ActionRelations.EqualExtentReading,
      ActionRelations.Han,query,Reading,h]

def ap : List Phone := [oral .a,.c (.stop .labial .voiceless)]
def dat : List Phone := [.c (.stop .retroflex .voiced),oral .a,
  .c (.stop .retroflex .voiceless)]
def augment : List Phone := [.c (.stop .dental .voiceless),oral .i,
  .c (.stop .dental .voicelessAsp),oral .u,.c (.stop .velar .voiceless)]

def krtLog := Markers.parse (.affix false false) ap
def endingLog := Markers.parse (.affix true false) dat
def extraLog := Markers.parse .otherInstruction augment
def residue (log : Markers.Log) := Markers.spell (Markers.audible log)
def lost (log : Markers.Log) := Markers.spell (Markers.deleted log)

/-- The pronunciation vowel is removed separately, after final k is
identified. In particular the parsed residue of the augment still has u. -/
def insertText := Markers.spell (Markers.audible extraLog).dropLast

theorem marker_account :
    Markers.source krtLog = ap ∧ Markers.source endingLog = dat ∧
    Markers.source extraLog = augment ∧
    (residue krtLog,lost krtLog) = ("a","p") ∧
    (residue endingLog,lost endingLog) = ("a","ḍṭ") ∧
    (residue extraLog,lost extraLog,insertText) = ("tithu","k","tith") :=
  ⟨(Markers.accounting _ _).1,(Markers.accounting _ _).1,
    (Markers.accounting _ _).1,rfl,rfl,rfl⟩

def initial : Pre → String
  | .sam => (HanNouns.samBeforeGh.head?.bind Phonemes.slpToIAST?).getD ""
  | .ud => B053.beforeGh .ud
  | .ni => B053.beforeGh .ni

def normalized (x : Input) :=
  let y := (query x).y
  initial x.pre ++ y.host ++
    (if y.tail == ActionRelations.add .ap then residue krtLog else "")

def primary (x : Input) :=
  if permitted x then some (normalized x) else none

-- connects: Panini.Certified.ActionRelations | Panini.Derivation.HanNouns | primary_iff | The approved reduced host and ap take the normalized preverb spelling, including the homorganic nasal before gh.
theorem primary_iff (x : Input) (s : String) :
    primary x = some s ↔ Reading x ∧ s = lemma x.pre := by
  unfold primary
  split
  · rename_i h
    have a := (permitted_iff x).mp h
    have e : normalized x = lemma x.pre := by
      unfold normalized query
      rw [a.2.1]
      cases x.pre <;> rfl
    simp [a,e,eq_comm]
  · rename_i h
    simp [mt (permitted_iff x).mpr h]

def base (s : String) (c : Case) (m : Numerals.Completion) : Numerals.Base :=
  {lemma := s,kind := .nonNumeral,source := c,meaning := m,lastAffix := some "ap"}

def marked (s : String) : Numerals.Formation :=
  ⟨s,.stemEnd (Markers.spell augment),Markers.spell dat⟩

def request (s : String) (c : Case) (m : Numerals.Completion) : Numerals.Ordinal :=
  ⟨base s c m,marked s⟩

/-- Even on the correct source case and reading the basic ḍaṭ grant
cannot explain this result. This holds for every proposed formation. -/
theorem no_general (s : String) (c : Case) (m : Numerals.Completion)
    (f : Numerals.Formation) :
    Numerals.defaultOrdinal ⟨base s c m,f⟩ = false := by
  rw [← Bool.not_eq_true,Numerals.exactCompletion.iff_spec]
  simp [Numerals.defaultSpec,Numerals.counts,base]

theorem special_iff (p : Pre) (c : Case) (m : Numerals.Completion) :
    Numerals.tithuk (request (lemma p) c m) = true ↔
      p = .sam ∧ c = .gen ∧ m = .completesCount := by
  rw [Numerals.exactTithuk.iff_spec]
  have d : Markers.spell dat = "ḍaṭ" := rfl
  have t : Markers.spell augment = "tithuk" := rfl
  cases p <;> simp [Numerals.tithukSpec,Numerals.ordinalContext,request,base,
    lemma,marked,d,t] <;> decide

-- connects: Panini.Certified.ActionRelations | Panini.Certified.Numerals | extension_iff | Only the aggregate supplies the stem of the special ordinal grant, with a genitive support and the completion sense.
theorem extension_iff (x : Input) (c : Case) (m : Numerals.Completion) :
    (∃ s, primary x = some s ∧ Numerals.tithuk (request s c m) = true) ↔
      x.key = "han" ∧ x.sounds = "han" ∧ x.pre = .sam ∧ x.role = .action ∧
      .aggregate ∈ x.facts ∧ c = .gen ∧ m = .completesCount := by
  simp only [primary_iff,and_assoc,exists_and_left,exists_eq_left,special_iff]
  cases p : x.pre <;> simp [Reading,p,and_assoc]

/-! ## Place the augment and interpret the surviving suffix

The only aspirated stops in these normalized hosts and inserts are gh
and th. Use the SLP1 codes G and T as single segment identifiers for
those digraphs. The recorded gap in saṅgha is therefore five.
-/

def segments : List Char → List Nat
  | [] => []
  | 'g' :: 'h' :: rest => 'G'.toNat :: segments rest
  | 't' :: 'h' :: rest => 'T'.toNat :: segments rest
  | c :: rest => c.toNat :: segments rest

def insertion (s : String) (gap : Nat) (out : List Nat) : PronounScope.Insertion :=
  ⟨if lost extraLog == "k" then .augmentOf .kit else .otherAugment,
   segments s.toList,segments insertText.toList,gap,out⟩

theorem position_iff (s : String) (gap : Nat) (out : List Nat) :
    PronounScope.edgeInsert (insertion s gap out) = true ↔
      gap = (segments s.toList).length ∧
      out = segments s.toList ++ segments "tith".toList := by
  rw [PronounScope.exactEdgeAugment.iff_spec]
  have hk : lost extraLog = "k" := rfl
  have ht : insertText = "tith" := rfl
  simp [PronounScope.edgeSpec,insertion,hk,ht]
  constructor
  · rintro ⟨l,_,e,a,b,rfl⟩
    simp only [List.append_nil] at e b
    rw [e]
    exact ⟨a,b⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨segments s.toList,[],by simp⟩

def realize (f : Numerals.Formation) : Option String :=
  let full := f.stem ++ insertText
  let hs := segments f.stem.toList
  let q := insertion f.stem hs.length (hs ++ segments insertText.toList)
  if f.augment == .stemEnd (Markers.spell augment) &&
     f.affix == Markers.spell dat && PronounScope.edgeInsert q then
    some (full ++ residue endingLog)
  else none

-- connects: Panini.Derivation.Markers | Panini.Certified.PronounScope | realized_iff | The stem-final k-marked augment and the separately parsed ḍaṭ preserve the host vowel before tith.
theorem realized_iff (f : Numerals.Formation) (s : String) :
    realize f = some s ↔ f.augment = .stemEnd "tithuk" ∧ f.affix = "ḍaṭ" ∧
      s = f.stem ++ "titha" := by
  have d : Markers.spell dat = "ḍaṭ" := rfl
  have t : Markers.spell augment = "tithuk" := rfl
  have u : insertText = "tith" := rfl
  have a : residue endingLog = "a" := rfl
  simp [realize,d,t,u,a,position_iff,String.append_assoc,
    show "tith" ++ "a" = "titha" from rfl,and_assoc,eq_comm (a := s)]

def issue (s : String) : View → Option (Option Numerals.Formation × String)
  | .support => some (none,s)
  | .member c m _ =>
    let q := request s c m
    if Numerals.tithuk q then
      (realize q.output).map fun w => (some q.output,w)
    else none

def history (p : Pre) : View → Option Numerals.Formation
  | .support => none
  | .member .. => some ⟨lemma p,.stemEnd "tithuk","ḍaṭ"⟩

def target (p : Pre) : View → String
  | .support => lemma p
  | .member .. => lemma p ++ "titha"

-- connects: Panini.Certified.Numerals | Panini.Certified.PronounScope | issued_iff | The sole listed nonnumeral in the primary inventory gives an end insertion before the suffix vowel.
theorem issued_iff (p : Pre) (v : View) (f : Option Numerals.Formation) (s : String) :
    issue (lemma p) v = some (f,s) ↔
      Eligible p v ∧ f = history p v ∧ s = target p v := by
  cases v with
  | support => simp [issue,Eligible,history,target,eq_comm]
  | member c m o =>
    have e : realize (request (lemma p) c m).output = some (lemma p ++ "titha") :=
      (realized_iff ..).mpr ⟨rfl,rfl,rfl⟩
    have r : (request (lemma p) c m).output =
        Numerals.Formation.mk (lemma p) (.stemEnd "tithuk") "ḍaṭ" := rfl
    by_cases h : Numerals.tithuk (request (lemma p) c m) = true
    · rw [issue,if_pos h,e,r]
      simp [Eligible,history,target,(special_iff ..).mp h,eq_comm]
    · rw [issue,if_neg h]
      simp [Eligible,mt (special_iff ..).mpr h]

structure Site where
  stem : String
  outer : Case
  number : Count

abbrev Record := String × Option Numerals.Formation

def select (x : Input) : Option (Record × Site) := do
  let s ← primary x
  let (f,t) ← issue s x.view
  return ((s,f),⟨t,row x.view,x.number⟩)

def site (x : Input) : Site := ⟨target x.pre x.view,row x.view,x.number⟩

def Selected (x : Input) (r : Record) (j : Site) :=
  Domain x ∧ r = (lemma x.pre,history x.pre x.view) ∧ j = site x

theorem selected_iff (x : Input) (r : Record) (j : Site) :
    select x = some (r,j) ↔ Selected x r j := by
  constructor
  · intro h
    obtain ⟨s,h₁,h₂⟩ := Option.bind_eq_some.mp h
    obtain ⟨⟨f,t⟩,h₂,e⟩ := Option.bind_eq_some.mp h₂
    obtain ⟨a,rfl⟩ := (primary_iff ..).mp h₁
    obtain ⟨b,rfl,rfl⟩ := (issued_iff ..).mp h₂
    cases e
    exact ⟨⟨a,b⟩,rfl,rfl⟩
  · rintro ⟨⟨a,b⟩,rfl,rfl⟩
    have e := (primary_iff x (lemma x.pre)).mpr ⟨a,rfl⟩
    have d := (issued_iff x.pre x.view (history x.pre x.view)
      (target x.pre x.view)).mpr ⟨b,rfl,rfl⟩
    simp [select,e,d,site]

def formation : Pass Input Record Site where
  accepts := Domain
  allows := Selected
  run x := (select x).toList
  checked x r j := by simp [selected_iff]
  progress x :=
    ⟨fun h => ⟨_,_,h,rfl,rfl⟩,fun ⟨_,_,h,_,_⟩ => h⟩

/-- Supply a complete stem to the short-a parser. The first component
of every emitted pair is the parsed stem without the final a. -/
def Declines (j : Site) (b w : String) :=
  Integration.Retroflex.base? j.stem = some b ∧
  (j.outer,j.number) ∈ Paradigm.analyze j.stem .masc w

def inflection : Pass Site String String where
  accepts j := ∃ b, Integration.Retroflex.base? j.stem = some b
  allows := Declines
  run j := (Integration.Retroflex.base? j.stem).toList.flatMap fun b =>
    (Paradigm.forms b .masc j.outer j.number).map (Prod.mk b)
  checked := by
    intro j b w
    cases h : Integration.Retroflex.base? j.stem with
    | none => simp [h,Declines]
    | some k =>
      simp [Declines,h,Paradigm.analyze,Paradigm.mem_search_iff,and_comm]
      constructor
      · rintro ⟨a,⟨e,rfl⟩,d⟩
        exact ⟨e,d⟩
      · rintro ⟨e,d⟩
        exact ⟨w,⟨e,rfl⟩,d⟩
  progress := by
    intro j
    constructor
    · rintro ⟨b,h⟩
      refine ⟨b,Paradigm.form b .masc j.outer j.number,h,?_⟩
      rw [Paradigm.analyze,h]
      exact (Paradigm.mem_search_iff ..).mpr (Paradigm.form_mem ..)
    · rintro ⟨b,_,h,_⟩
      exact ⟨b,h⟩

def body (p : Pre) : View → String
  | .support => match p with
    | .sam => "saṅgh"
    | .ud => "udgh"
    | .ni => "nigh"
  | .member .. => lemma p ++ "tith"

theorem parsed (p : Pre) (v : View) :
    Integration.Retroflex.base? (target p v) = some (body p v) := by
  cases p <;> cases v <;> rfl

theorem feeds : formation.Feeds inflection := by
  rintro x r j ⟨_,_,rfl⟩
  exact ⟨_,parsed x.pre x.view⟩

def grammar := formation.chain inflection feeds

def Word (x : Input) (w : String) :=
  Domain x ∧ (row x.view,x.number) ∈ Paradigm.analyze (target x.pre x.view) .masc w

-- connects: Panini.Certified.ActionRelations | Panini.Grammar.Paradigm | trace_iff | The lexical conditions, secondary history and parsed inflection site are recoverable from each run.
theorem trace_iff (x : Input) (r : Record) (j : Site) (b w : String) :
    ((r,j,b),w) ∈ grammar.run x ↔
      Word x w ∧ r = (lemma x.pre,history x.pre x.view) ∧ j = site x ∧
      b = body x.pre x.view := by
  rw [grammar.checked]
  change Selected x r j ∧ Declines j b w ↔ _
  constructor
  · rintro ⟨⟨h,rfl,rfl⟩,e,d⟩
    exact ⟨⟨h,d⟩,rfl,rfl,Option.some.inj (e.symm.trans (parsed ..))⟩
  · rintro ⟨⟨h,d⟩,rfl,rfl,rfl⟩
    exact ⟨⟨h,rfl,rfl⟩,parsed ..,d⟩

-- connects: Panini.Certified.Numerals | Panini.Grammar.Paradigm | sound_complete | The independently analysed cell is reached exactly on the eligible support or completing-member reading.
theorem sound_complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Word x w := by
  constructor
  · intro h
    obtain ⟨⟨⟨r,j,b⟩,v⟩,u,e⟩ := List.mem_map.mp h
    rw [← e]
    exact ((trace_iff ..).mp u).1
  · intro h
    exact List.mem_map.mpr
      ⟨_,(trace_iff ..).mpr ⟨h,rfl,rfl,rfl⟩,rfl⟩

theorem continues {x : Input} {r : Record} {j : Site}
    (h : select x = some (r,j)) :
    ∃ b w, ((r,j,b),w) ∈ grammar.run x := by
  exact formation.continues inflection feeds (by simp [formation,h])

theorem progress (x : Input) :
    Domain x ↔ ∃ w, w ∈ grammar.outputs x := by
  constructor
  · intro h
    have e : select x = some ((lemma x.pre,history x.pre x.view),site x) :=
      (selected_iff ..).mpr ⟨h,rfl,rfl⟩
    obtain ⟨b,w,u⟩ := continues e
    exact ⟨w,List.mem_map.mpr ⟨_,u,rfl⟩⟩
  · rintro ⟨w,h⟩
    exact ((sound_complete x w).mp h).1

/-- A fixed chain, with a single primary candidate and at most one
extension. The fact and segment scans recurse on strictly shorter
lists. Only the final pause computation can branch. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 2 := by
  change ((formation.chain inflection feeds).run x).length ≤ 2
  simp only [Pass.chain,formation,inflection]
  cases h : select x with
  | none => simp
  | some a =>
    rcases a with ⟨r,j⟩
    cases hb : Integration.Retroflex.base? j.stem <;> simp [hb,Paradigm.alternatives]
    split <;> decide

/-- Case syncretism on the derivative can never change the number
recovered for the completing member, even across different group facts. -/
theorem same_number {x y : Input} {s t c d : Case} {m n : Numerals.Completion}
    {w : String} (u : x.view = .member s m c) (v : y.view = .member t n d)
    (a : w ∈ grammar.outputs x) (b : w ∈ grammar.outputs y) :
    x.number = y.number := by
  obtain ⟨⟨_,h⟩,k⟩ := (sound_complete ..).mp a
  obtain ⟨⟨_,j⟩,l⟩ := (sound_complete ..).mp b
  rw [u] at h k
  rw [v] at j l
  simp only [Eligible] at h j
  simp only [h.1,j.1,Paradigm.analyze,parsed,Paradigm.mem_search_iff,body,row] at k l
  exact Paradigm.masculine_number k l

def group : Input := {pre := .sam,role := .action,facts := [.aggregate]}
def praise : Input := {pre := .ud,role := .object,facts := [.praised]}
def measured (h b : Nat) : Input := {pre := .ni,role := .object,height := h,breadth := b}
def complete (x : Input) (c : Case) := {x with view := .member .gen .completesCount c}

theorem examples :
    grammar.outputs group = ["saṅghasya"] ∧
    grammar.outputs (complete group .nom) = ["saṅghatithaḥ"] ∧
    grammar.outputs (complete group .abl) = ["saṅghatithāt","saṅghatithād"] ∧
    grammar.outputs {complete group .instr with number := .du} = ["saṅghatithābhyām"] ∧
    grammar.outputs praise = ["udghasya"] ∧
    grammar.outputs (measured 11 11) = ["nighasya"] := by decide

theorem controls :
    grammar.outputs (complete praise .nom) = [] ∧
    grammar.outputs (complete (measured 11 11) .nom) = [] ∧
    grammar.outputs {group with pre := .ud} = [] ∧
    grammar.outputs {group with role := .agent} = [] ∧
    grammar.outputs (measured 11 10) = [] ∧
    grammar.outputs (measured 0 0) = [] ∧
    grammar.outputs {group with view := .member .loc .completesCount .nom} = [] ∧
    grammar.outputs {group with view := .member .gen .physicalFilling .nom} = [] := by
  decide

-- connects: Panini.Batch.B104 | Panini.Certified.PronounScope | boundary | Recover the listed formation while rejecting a right spelling at a wrong gap or with the wrong owner.
theorem boundary :
    realize (marked "saṅgha") = some (B104.render .sangha (.onBase .tithuk)) ∧
    PronounScope.edgeInsert (insertion "saṅgha" 5 (segments "saṅghatith".toList)) = true ∧
    PronounScope.edgeInsert (insertion "saṅgha" 4 (segments "saṅghatith".toList)) = false ∧
    realize ⟨"saṅgha",.suffixStart "tithuk","ḍaṭ"⟩ = none := by decide

end Panini.Whole.MassName
