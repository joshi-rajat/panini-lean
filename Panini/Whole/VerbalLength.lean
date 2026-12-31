import Panini.Whole.Lyap
import Panini.Whole.NasalPlace
import Panini.Whole.BhujAugment
import Panini.Certified.StemLength

/-!
# The two independent choices behind the three gerunds of kramu

One noniterated, unexpressed earlier action with its own interval, no
upapadas, and an independently interpreted principal action. Use the
ordinary temporal sense of 3.4.21. Inputs identify the root readings
kramu in stepping, śamu and damu in calming, or tamu in longing.
Pra and upa are supplied as single indeclinable first members of
gati compounds ending in the derivative of kramu. The other readings
are uncompounded. No inference of compounds or senses from strings.

StrideVoice treats finite laṭ. Lyap supplies the parsed affixes but its
three lexical roots do not include these four. LostNasal starts with
an authorized suffix on different roots and stops before tripādī.
Here one live suffix controls both the vowel of the root and whether
its m is immediately before t. Output is the gerund in ordinary IAST,
without accent, optional recitation variants, or external sandhi.

Kāśikā on 6.4.18 actually gives krantvā, krāntvā, kramitvā, prakramya
and upakramya. Nyāsa there contrasts the obligatory length of 6.4.15
and explains the precedence of lyap. Kāśikā on 7.2.56 gives śamitvā,
śāntvā, tamitvā, tāntvā, damitvā and dāntvā. The Nyāsa lists the
short-u entries. No additional verb forms are inferred from those lists.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.18.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.15.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.56.htm

The action reading has no actual middle ending or agent noun. The
middle restriction in 7.2.36 therefore supplies no prohibition. In
7.1.37 use the final-compound reading. For lyap, y alone excludes
the length and augment sites regardless of transferred kit properties.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.21.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.37.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.36.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.2.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.18.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.24.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.58.htm
-/

namespace Panini.Whole.VerbalLength
open Batch Certified Derivation
open B008 (Phone oral)
open Lyap (Suffix)

inductive Root where
  | kram | sham | tam | dam
  deriving DecidableEq

inductive Reading where
  | simple (r : Root) | praKram | upaKram
  deriving DecidableEq

def Reading.root : Reading → Root
  | .simple r => r
  | _ => .kram

def Reading.first : Reading → Option String
  | .simple _ => none
  | .praKram => some "pra"
  | .upaKram => some "upa"

structure Input where
  reading : Reading
  agent : Nat
  mainAgent : Nat
  started : Nat
  completed : Nat
  mainStart : Nat

def Domain (x : Input) :=
  x.started ≤ x.completed ∧ x.agent = x.mainAgent ∧ x.completed < x.mainStart

/-- Local keys for the otherwise unnamed roots in Nonfinite. -/
def key : Root → Nonfinite.Root
  | .kram => .other 1
  | .sham => .other 2
  | .tam => .tam
  | .dam => .other 3

def proposal (x : Input) : Nonfinite.Sequence :=
  let b : Nonfinite.Input :=
    {root := key x.reading.root, pre := x.reading.first.toList, out := .defer}
  {i := {b with out := .build (Nonfinite.attach b .ktva)},
   agent := x.agent, mainAgent := x.mainAgent, time := x.completed, mainTime := x.mainStart}

def grant (x : Input) :=
  decide (x.started ≤ x.completed) && Nonfinite.earlier (proposal x)

theorem grant_iff (x : Input) : grant x = true ↔ Domain x := by
  simp [grant,Nonfinite.exactEarlier.iff_spec,Nonfinite.EarlierSpec,Nonfinite.Prior,
    Nonfinite.Takes,Nonfinite.Form,Nonfinite.attach,proposal,Domain,List.append_assoc]

def compound (x : Input) : NasalPositions.Compound :=
  let affix := match (proposal x).i.out with
    | .build xs => if xs.getLast? == some (.affix .ktva) then Lyap.label .ktva else ""
    | _ => ""
  match (proposal x).i.pre with
  | [w] => ⟨.indeclinable w,true,affix⟩
  | _ => ⟨.none,false,affix⟩

def replace (x : Input) :=
  CompoundGender.check NasalPositions.absolutive
    ⟨compound x,(Lyap.label .lyap,[.listed .y,.listed .a])⟩

theorem replace_iff (x : Input) : replace x = true ↔ x.reading.first ≠ none := by
  rw [replace,NasalPositions.exactLyap.iff_spec]
  cases e : x.reading <;>
    simp [NasalPositions.Lyap,compound,proposal,Nonfinite.attach,e,Reading.first,
      show Lyap.label .ktva = "ktvā" from rfl,show Lyap.label .lyap = "lyap" from rfl]
  all_goals rfl

def selected (x : Input) : Option Suffix :=
  if grant x then some (if replace x then .lyap else .ktva) else none

def ending (a : Reading) : Suffix :=
  if a.first = none then .ktva else .lyap

-- connects: Panini.Certified.Nonfinite | Panini.Certified.NasalPositions | selected_iff | Only an earlier action of the same actor supplies the final ktvā considered for compound replacement.
theorem selected_iff (x : Input) (s : Suffix) :
    selected x = some s ↔ Domain x ∧ s = ending x.reading := by
  by_cases d : Domain x
  · rw [selected,if_pos ((grant_iff x).mpr d),and_iff_right d,Option.some.injEq]
    rw [eq_comm]
    by_cases h : x.reading.first = none <;> simp [replace_iff,ending,h]
  · simp [selected,grant_iff,d]

/-! Read the final nasalized u on the original root. In particular,
the newly exposed m is part of the audible root. -/

def opening : Root → List Phone
  | .kram => [Bhuj.ka,.c .r]
  | .sham => [.c .sh]
  | .tam => [.c (.stop .dental .voiceless)]
  | .dam => [.c (.stop .dental .voiced)]

def taught (r : Root) := opening r ++ [oral .a,Bhuj.ma,Phone.v .u .unspecified true]
def log (r : Root) := Markers.parse .root (taught r)
def marks (r : Root) := (log r).filterMap Bhuj.key
def host (r : Root) := (Markers.spell (Markers.audible (log r))).toList.map
  (fun c => if c = 'ś' then 'S' else c)

theorem parsed (r : Root) :
    ItMarkers.nasalSpec
      {domain := .root,text := taught r,pos := (opening r).length + 2,
       span := [.v .u .unspecified true]} ∧
    Markers.source (log r) = taught r ∧
    Markers.audible (log r) = opening r ++ [oral .a,Bhuj.ma] ∧ marks r = ['u'] := by
  refine ⟨(ItMarkers.exactNasal.iff_spec _).mp ?_,(Markers.accounting ..).1,?_,?_⟩
  all_goals cases r <;> rfl

def right (s : Suffix) (i : Bool) :=
  if i then 'i' :: Lyap.slp s else Lyap.slp s

def trial (r : Root) (s : Suffix) (i : Bool) : AugmentChoices.Query :=
  {root := String.mk (host r), markers := marks r,
   category := if Absolutives.assigns (Lyap.classOf s) .ardhadhatuka then .ardha else .other,
   affix := if s = .ktva then .ktva else .other,
   onset := (Lyap.slp s).headD ' ', tail := (Lyap.slp s).tail, out := right s i}

def permit (r : Root) (s : Suffix) (i : Bool) :=
  if AugmentChoices.defaultRun (trial r s true) then
    AugmentChoices.uditRun (trial r s i)
  else !i

open AugmentChoices in
theorem default_iff (r : Root) (s : Suffix) :
    defaultRun (trial r s true) = true ↔ s = .ktva := by
  have h := (Absolutives.exactRemainder.iff_spec _).mpr (Lyap.markers s).2.2.1
  rw [exactDefault.iff_spec]
  simp only [DefaultIt,Site,Short,trial,h,if_true,true_and]
  cases s <;> unfold Val <;> decide

open AugmentChoices in
-- connects: Panini.Certified.ItMarkers | Panini.Certified.AugmentChoices | permit_iff | The recovered short u allows omission of iṭ beside its insertion when the surviving suffix starts with t.
theorem permit_iff (r : Root) (s : Suffix) (i : Bool) :
    permit r s i = true ↔ i = false ∨ s = .ktva := by
  unfold permit
  split
  · rename_i h
    have k := (default_iff r s).mp h
    have site : Site (trial r s i) := ((exactDefault.iff_spec _).mp h).1
    rw [exactUdit.iff_spec]
    refine iff_of_true ⟨site,?_,?_,?_⟩ (.inr k)
    · subst s
      rfl
    · change 'u' ∈ marks r
      rw [(parsed r).2.2.2]
      exact .head _
    · subst s
      cases i
      · exact .inl rfl
      · exact .inr rfl
  · rename_i h
    simp [mt (default_iff r s).mpr h]

def augments (r : Root) (s : Suffix) := [false,true].filter (permit r s)

theorem augments_eq (r : Root) (s : Suffix) :
    augments r s = if s = .ktva then [false,true] else [false] := by
  cases s <;> simp [augments,List.filter_cons,permit_iff]

/-! ## The surviving boundary, before nasal substitution -/

def live (s : Suffix) (i : Bool) : StemLength.Affix :=
  {tag := if s = .ktva then .ktva else .lyap,
   onset := (right s i).head?,
   markers := if s = .ktva ∧ Retention.suppress (Bhuj.suppress i) then []
              else Lyap.tags s}

def Touch (s : Suffix) (i : Bool) := s = .ktva ∧ i = false

theorem onset_iff (s : Suffix) (i : Bool) :
    StemLength.Jhal (live s i) ↔ Touch s i := by
  rw [← StemLength.jhal_iff]
  cases s <;> cases i <;> unfold Touch <;> decide

theorem marked_iff (s : Suffix) (i : Bool) :
    StemLength.KviOrMarked (live s i) ↔ Touch s i := by
  have h : Retention.suppress (Bhuj.suppress i) = true ↔ i = true :=
    (Retention.exactLoss.iff_spec _).trans (Bhuj.hypothetical i)
  rw [StemLength.KviOrMarked,onset_iff]
  simp only [StemLength.KNg,live,h]
  cases s <;> cases i <;> unfold Touch <;> decide

def front (r : Root) := (host r).dropLast.dropLast

def probe (r : Root) (s : Suffix) (i l : Bool) : StemLength.Verbal :=
  {stem := ⟨front r,'a',['m'],front r ++ [if l then 'A' else 'a','m']⟩,
   affix := live s i}

def general (r : Root) (s : Suffix) (i : Bool) :=
  StemLength.nasalRun (probe r s i true)

-- connects: Panini.Whole.BhujAugment | Panini.Certified.StemLength | general_iff | The actual front of the suffix controls both the seṭ kit prohibition and the ordinary length test.
theorem general_iff (r : Root) (s : Suffix) (i : Bool) :
    general r s i = true ↔ Touch s i := by
  rw [general,StemLength.exactFinalNasal.iff_spec,StemLength.FinalNasal]
  refine ⟨fun h => (marked_iff ..).mp h.1,fun h => ⟨(marked_iff ..).mpr h,?_,?_⟩⟩
  · exact ⟨'m',rfl,by unfold StemLength.Nasal; decide⟩
  · exact ⟨'A',.inl ⟨rfl,rfl⟩,rfl⟩

/-- Obtain the executable argument of the published certificate, whose
underlying quantity checker is module-private. -/
private def kramTest {f : StemLength.Verbal → Bool}
    (_ : RuleExact "6.4.18" f StemLength.KramChoice) := f

def shortOption (r : Root) (s : Suffix) (i : Bool) :=
  kramTest StemLength.exactKram (probe r s i false)

theorem short_iff (r : Root) (s : Suffix) (i : Bool) :
    shortOption r s i = true ↔ r = .kram ∧ Touch s i := by
  refine (StemLength.exactKram.iff_spec (probe r s i false)).trans ?_
  simp only [StemLength.KramChoice,probe,onset_iff]
  cases r <;> cases s <;> cases i <;> unfold Touch <;> decide

/-- The exceptional rule allows one additional short form in a site
where the general rule would force a long vowel. -/
def quantities (r : Root) (s : Suffix) (i : Bool) : List Bool :=
  if general r s i then
    if shortOption r s i then [false,true] else [true]
  else [false]

def Quantity (r : Root) (s : Suffix) (i l : Bool) :=
  (l = true → Touch s i) ∧ (Touch s i → r = .kram ∨ l = true)

theorem quantities_iff (r : Root) (s : Suffix) (i l : Bool) :
    l ∈ quantities r s i ↔ Quantity r s i l := by
  by_cases t : Touch s i <;> by_cases k : r = .kram <;> cases l <;>
    simp [quantities,general_iff,short_iff,Quantity,t,k]

/-! ## Internal m immediately before the now audible onset

Use NasalPlace's internal contact interface, where the two stages
are 8.3.24 followed by 8.4.58. In particular, spelling n after r
here does not trigger a fresh retroflexion scan.
-/

def initial (s : Suffix) (i : Bool) : Sound :=
  match (live s i).onset with
  | some 't' => .t
  | some 'y' => .y
  | _ => .i

def seam (s : Suffix) (i : Bool) :=
  match NasalPlace.assimilate .m (initial s i) with
  | some (.bare z) => B175.code z
  | _ => 'm'

theorem dental : NasalPlace.assimilate .m .t = some (.bare .n) := by
  apply (NasalPlace.assimilate_iff ..).mpr
  exact ⟨⟨rfl,rfl,.inr rfl,⟨.t,rfl,by decide⟩,rfl⟩,
    ⟨rfl,rfl,.bare .n,.inr (.inr (.inr (.inl ⟨by decide,rfl⟩))),.inl rfl⟩⟩

theorem seam_eq (s : Suffix) (i : Bool) :
    seam s i = if s = .ktva ∧ i = false then 'n' else 'm' := by
  cases s <;> cases i
  · rw [seam,show initial .ktva false = .t from rfl,dental]
    rfl
  all_goals rfl

def decode : Char → Char
  | 'S' => 'ś'
  | 'A' => 'ā'
  | c => c

def render (a : Reading) (s : Suffix) (i l : Bool) :=
  let w := (probe a.root s i l).stem.result
  a.first.getD "" ++ String.mk ((w.dropLast ++ [seam s i] ++ (trial a.root s i).out).map decode)

/-- The observable form is specified directly by the lexical onset,
quantity, and remaining material after that vowel. -/
def lead : Root → String
  | .kram => "kr"
  | .sham => "ś"
  | .tam => "t"
  | .dam => "d"

def form (a : Reading) (s : Suffix) (i l : Bool) :=
  a.first.getD "" ++ lead a.root ++ (if l then "ā" else "a") ++
    (if i then "mi" else if s = .ktva then "n" else "m") ++
    (if s = .ktva then "tvā" else "ya")

theorem render_eq (a : Reading) (s : Suffix) (i l : Bool) :
    render a s i l = form a s i l := by
  simp only [render,seam_eq,form]
  cases a with
  | simple r => cases r <;> cases s <;> cases i <;> cases l <;> rfl
  | _ => cases s <;> cases i <;> cases l <;> rfl

/-! ## Exhaustiveness for arbitrary participants and times

The trace records the replacement, presence of iṭ, then the quantity.
Neither these decisions nor a suffix license are supplied in Input.
-/

abbrev Trace := Suffix × Bool × Bool

def run (x : Input) : List (Trace × String) :=
  (selected x).toList.flatMap fun s =>
    (augments x.reading.root s).flatMap fun i =>
      (quantities x.reading.root s i).map fun l => ((s,i,l),render x.reading s i l)

def Derives (x : Input) (t : Trace) (w : String) :=
  Domain x ∧ t.1 = ending x.reading ∧ (t.2.1 = false ∨ t.1 = .ktva) ∧
    Quantity x.reading.root t.1 t.2.1 t.2.2 ∧
    w = form x.reading t.1 t.2.1 t.2.2

theorem augments_iff (r : Root) (s : Suffix) (i : Bool) :
    i ∈ augments r s ↔ i = false ∨ s = .ktva := by
  rw [augments,List.mem_filter,permit_iff]
  exact and_iff_right (by cases i <;> simp)

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.StemLength | trace_iff | Optional iṭ gives exactly one vowel length, while only unaugmented ktvā after kram supports both quantities.
-- connects: Panini.Certified.StemLength | Panini.Whole.NasalPlace | trace_iff | The same resolved suffix that licences length governs internal m to dental n in the printed word.
theorem trace_iff (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Derives x t w := by
  obtain ⟨s,i,l⟩ := t
  simp only [run,List.mem_flatMap,Option.mem_toList,Option.mem_def,selected_iff,
    List.mem_map,Prod.mk.injEq,augments_iff,quantities_iff,render_eq,Derives]
  constructor
  · rintro ⟨_,⟨d,e⟩,_,a,_,q,⟨rfl,rfl,rfl⟩,rfl⟩
    exact ⟨d,e,a,q,rfl⟩
  · rintro ⟨d,e,a,q,rfl⟩
    exact ⟨s,⟨d,e⟩,i,a,l,q,⟨rfl,rfl,rfl⟩,rfl⟩

theorem continues (x : Input) (s : Suffix) (i : Bool)
    (h : selected x = some s) (a : i ∈ augments x.reading.root s) :
    ∃ l w, ((s,i,l),w) ∈ run x := by
  obtain ⟨d,e⟩ := (selected_iff ..).mp h
  let l := decide (s = .ktva ∧ i = false)
  refine ⟨l,form x.reading s i l,(trace_iff ..).mpr
    ⟨d,e,(augments_iff ..).mp a,?_,rfl⟩⟩
  exact ⟨of_decide_eq_true,fun t => .inr (decide_eq_true t)⟩

theorem progress (x : Input) : Domain x ↔ ∃ t w, Derives x t w := by
  constructor
  · intro d
    have h := (selected_iff x (ending x.reading)).mpr ⟨d,rfl⟩
    obtain ⟨l,w,m⟩ := continues x _ false h ((augments_iff ..).mpr (.inl rfl))
    exact ⟨_,_,(trace_iff ..).mp m⟩
  · rintro ⟨_,_,h⟩
    exact h.1

def grammar : Pass Input Trace String where
  accepts := Domain
  allows := Derives
  run := run
  checked := trace_iff
  progress := progress

theorem words_iff (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ ∃ t, Derives x t w :=
  Pass.realizes grammar x w

/-- Acyclic stages traverse fixed lexical material. Even when both
augment decisions survive, only the first can branch in quantity. -/
theorem bound (x : Input) : (run x).length ≤ 3 := by
  cases h : selected x with
  | none => simp [run,h]
  | some s =>
    cases s <;> by_cases k : x.reading.root = .kram <;>
      simp [run,h,augments_eq,quantities,general_iff,short_iff,Touch,k]

theorem short_dental (x : Input) (w : String) :
    ((Suffix.ktva,false,false),w) ∈ run x ↔
      Domain x ∧ x.reading = .simple .kram ∧ w = "krantvā" := by
  rw [trace_iff]
  cases h : x.reading with
  | simple r =>
    cases r <;> simp [Derives,h,ending,Reading.first,Reading.root,Quantity,Touch,form,lead]
  | _ => simp [Derives,h,ending,Reading.first]

def sample (a : Reading) : Input := ⟨a,9,9,1,3,4⟩

theorem witnesses :
    grammar.outputs (sample (.simple .kram)) = ["krantvā","krāntvā","kramitvā"] ∧
    grammar.outputs (sample .praKram) = ["prakramya"] ∧
    grammar.outputs (sample .upaKram) = ["upakramya"] ∧
    grammar.outputs (sample (.simple .sham)) = ["śāntvā","śamitvā"] ∧
    grammar.outputs (sample (.simple .tam)) = ["tāntvā","tamitvā"] ∧
    grammar.outputs (sample (.simple .dam)) = ["dāntvā","damitvā"] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    let x := sample (.simple .kram)
    run {x with agent := 8} = [] ∧ run {x with mainStart := 3} = [] ∧
    run {x with started := 4} = [] ∧
    "krāmitvā" ∉ grammar.outputs x ∧ "kramtvā" ∉ grammar.outputs x ∧
    "śantvā" ∉ grammar.outputs (sample (.simple .sham)) ∧
    "prakrāmya" ∉ grammar.outputs (sample .praKram) ∧
    "upakramitvā" ∉ grammar.outputs (sample .upaKram) := by
  simp only [witnesses.1,witnesses.2.1,witnesses.2.2.1,witnesses.2.2.2.1]
  decide

end Panini.Whole.VerbalLength
