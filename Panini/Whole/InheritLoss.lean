import Panini.Certified.Technical
import Panini.Certified.Bases
import Panini.Certified.RootChanges
import Panini.Certified.Declension
import Panini.Certified.LexicalChanges
import Panini.Certified.WordEndings
import Panini.Whole.RuFinish

/-!
# One silent su, two views of ahan and the next lexical member

We start at a parsed nominal edge in -han, with the left portion up
to h already realized. The key identifies lexical ahan even in a
tadanta compound. Its convergent verbal spelling is a negative control.
We take first singular su after marker separation, either internal to
a nominal compound without aluk, external after a neuter, or external
in masculine address (as in he dīrghāho 'tra). The input analysis is
responsible for lexical and gender licensing, the preceding vowel,
and any earlier stem operations. No other final-n loss applies here.

An internal su disappears before external inflection is considered.
For an external neuter the specific luk wins over singleton loss.
Both losses preserve the grouped pada. For the separate sup test on
ahan we use the explicit lumat prohibition of the Kāśikā at 8.2.69.
It has the same mask as the aṅga test at 1.1.63. This use does not
classify all pada-final rules as aṅga operations.

The right phones are a nonempty unaccented, unprotected unit in
saṃhitā, at short a or haś. Use the exact right key for the three
exceptions, with the Nyāsa's sthānivat alternative for the supplied
rātri → rātra substitution inside a compound. This is a grammatical
test only. The current right phones determine the contact and survive
in the result apart from absorbed short a. We assume no obstacle to
ordinary pūrvarūpa. Stop after the named ru → u, guṇa and pūrvarūpa
operations, before e.g. independent r + r treatment. No general
Tripādī scheduling, formation of compounds, lexical analysis or
prediction of the earlier rātri replacement is claimed.

Kāśikā and Nyāsa on the two readings, the lexical exclusions and
the distinction between ahar dadāti and he dīrghāho 'tra
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.68.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.69.htm
The technical tests and persistence of pada after luk
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.56.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.62.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.63.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.14.htm
The three grounds for loss and the contacts in the pinned numbering
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.23.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
-/

namespace Panini.Whole.InheritLoss
open Batch Certified
open B126 (Phone Form)
open WordEndings (Final)
open Elision (Loss)

structure Input where
  pre : Form := [.p .a]
  owner : String := "ahan"
  slot : Option B018.Sup := some 0
  inside : Bool := false
  gender : Declension.Gender := .neuter
  first : Phone
  rest : Form
  original : Option String := none

def right (x : Input) := Ru.spell (x.first :: x.rest)
def front (x : Input) := Ru.spell x.pre ++ "h"
def onset (x : Input) : Hiatus.Letter := {value := some x.first}

/-! Input scope and evidence are stated on the original analysis. -/

def Scope (x : Input) :=
  x.gender ≠ .feminine ∧
  (x.original = none ∨
    (x.inside = true ∧ x.original = some "rātri" ∧ right x = "rātra")) ∧
  (Hiatus.ShortA (onset x) ∨ Hiatus.Hash (onset x))

def Domain (x : Input) := Scope x ∧ x.slot = some 0 ∧ x.owner = "ahan"

def accepts (x : Input) :=
  x.gender != .feminine &&
  (x.original.isNone || (x.inside && x.original == some "rātri" && right x == "rātra")) &&
  (Hiatus.atShort (onset x) || Hiatus.hash (onset x))

theorem accepts_iff (x : Input) : accepts x = true ↔ Scope x := by
  simp [accepts,Scope,Hiatus.hash_iff,Hiatus.ShortA,Hiatus.atShort,onset,and_assoc]

def Named (x : Input) := x.inside = true ∨ x.gender = .neuter

def Disappearance (x : Input) (d : Loss) :=
  (Named x ∧ d = .named .luk) ∨ (¬ Named x ∧ d = .plain)

def internal (x : Input) : RootChanges.Internal :=
  ⟨.sup .first .sg,if x.inside then .pratipadika else .external,.luk⟩

def singular (x : Input) : Declension.Request Declension.Singular :=
  ⟨⟨(Ru.spell x.pre).toList ++ ['h','a','n'],.lexical x.owner,x.gender,.ordinary⟩,
   .nom,.sg,.luk⟩

def singleton (x : Input) : LexicalChanges.LossSite :=
  let l := x.pre ++ [.p .h,.p .a]
  ⟨l,.p .n,.neither,.su,x.gender == .masculine,.p .s,[],l ++ [.p .n]⟩

/-- Candidate for the su position. The occurrence itself is required
by the subsequent pada test, which also rejects a missing position. -/
def erase (x : Input) : Option Loss :=
  if RootChanges.internalLuk (internal x) ||
      Declension.singularRun .elision (singular x) then some (.named .luk)
  else if LexicalChanges.loss68 (singleton x) then some .plain else none

-- connects: Panini.Certified.Declension | Panini.Certified.LexicalChanges | erase_iff | The neuter singular blocks ordinary final su loss even at a consonant.
theorem erase_iff (x : Input) (d : Loss) :
    erase x = some d ↔ Disappearance x d := by
  have i : RootChanges.internalLuk (internal x) = true ↔ x.inside = true := by
    rw [RootChanges.exactInternal.iff_spec]
    cases h : x.inside <;> simp [RootChanges.internalSpec,internal,h]
  have n : Declension.singularRun .elision (singular x) = true ↔ x.gender = .neuter := by
    rw [Declension.neuterLuk.iff_spec]
    simp [Declension.singularSpec,Declension.Slot,Declension.condition,Declension.shortA,
      ← List.getLast?_eq_some_iff,singular]
  have l : LexicalChanges.loss68 (singleton x) = true := by
    rw [LexicalChanges.exactEnding.iff_spec]
    exact ⟨.inl ⟨rfl,.inl rfl⟩,rfl,rfl,rfl⟩
  simp only [erase,Bool.or_eq_true,i,n,l,if_true,Disappearance,Named]
  split <;> simp_all only [true_and,false_and,or_false,false_or,not_true_eq_false,
    not_false_eq_true,Option.some.injEq,eq_comm]

def event (x : Input) (d : Loss) : Technical.Event :=
  ⟨if x.slot = some 0 then some (.affix 0 [] [],⟨.s,[]⟩) else none,[[]],d⟩

def test (x : Input) (d : Loss) (s : Elision.Scope) : Technical.Test :=
  ⟨event x d,.suffix [0],s,0⟩

def grouped (x : Input) (d : Loss) : List Bases.Part :=
  if Technical.retain (test x d .other) then [.material x.owner,.affix (.sup 0)]
  else [.material x.owner]

-- connects: Panini.Certified.Technical | Panini.Certified.Bases | pada_iff | The lost occurrence licenses the whole word for either command, while an empty position fails.
theorem pada_iff (x : Input) (d : Loss) :
    Bases.word (grouped x d) = true ↔ x.slot = some 0 := by
  have r : Technical.retain (test x d .other) = true ↔ x.slot = some 0 := by
    rw [Technical.exactRetention.iff_spec]
    by_cases h : x.slot = some 0 <;>
      simp [Technical.retained,Technical.evidence,Technical.forbidden,Technical.whole,
        Technical.unheard,test,event,h]
  rw [Bases.exactWord.iff_spec]
  simp only [grouped,r]
  split
  · exact iff_of_true (.inl ⟨[.material x.owner],0,rfl⟩) ‹_›
  · rw [← Bases.exactWord.iff_spec]
    simp [Bases.word,‹x.slot ≠ some 0›]

def history (x : Input) (d : Loss) : WordEndings.SupHistory :=
  if Technical.prevent (test x d .anga) then .lumat else .ordinaryLopa

theorem history_eq (x : Input) (d : Loss) (h : x.slot = some 0) :
    history x d = if d = .plain then .ordinaryLopa else .lumat := by
  have block : Technical.prevent (test x d .anga) = true ↔ d ≠ .plain := by
    rw [Technical.exactBlocking.iff_spec]
    cases d <;> simp [Technical.blocked,Technical.evidence,Technical.forbidden,Technical.whole,
      Technical.unheard,test,event,h]
  unfold history
  split
  · exact (if_neg (block.mp ‹_›)).symm
  · have hd : d = .plain := Classical.byContradiction (mt block.mpr ‹_›)
    exact (if_pos hd).symm

/-! One grammatical label for rātri. Only its nominal identity
is inherited, so the inherited vowel never enters the spelling. -/

def labels (s : Option String) : List Nat := if s = some "rātri" then [1] else []

def probe (x : Input) : Technical.Inheritance :=
  let p : Technical.Properties := ⟨labels (some (right x)),labels x.original⟩
  ⟨p,.grammatical 1,p.self ++ p.original⟩

def nextKey (x : Input) := if Technical.inheritedRun (probe x) then "rātri" else right x

def Special (x : Input) :=
  right x = "rūpa" ∨ right x = "rātri" ∨ right x = "rathantara" ∨ x.original = some "rātri"

theorem special_iff (x : Input) :
    (nextKey x = "rūpa" ∨ nextKey x = "rātri" ∨ nextKey x = "rathantara") ↔ Special x := by
  have k : Technical.inheritedRun (probe x) = true ↔
      x.original = some "rātri" ∨ right x = "rātri" := by
    rw [Technical.exactInheritance.iff_spec]
    by_cases a : x.original = some "rātri" <;> by_cases b : right x = "rātri" <;>
      simp [Technical.inheritedSpec,probe,labels,a,b]
  simp only [nextKey,k,Special]
  split
  · rename_i h
    rcases h with h|h <;> simp [h]
  · rename_i h
    rw [not_or] at h
    simp [h.1,h.2]

def day (x : Input) (d : Loss) (f : Final) : WordEndings.Day :=
  {site := {key := x.owner,sound := .n,pada := Bases.word (grouped x d),out := f},
   ending := history x d,following := nextKey x}

def Edge (x : Input) := x.slot = some 0 ∧ x.owner = "ahan"
def HasRu (x : Input) (d : Loss) := d = .plain ∨ Special x

-- connects: Panini.Certified.Technical | Panini.Certified.WordEndings | alternatives | A single elided su supplies distinct word and stem evidence, with inherited rātri displacing plain r.
theorem alternatives (x : Input) (d : Loss) :
    (WordEndings.dayRu (day x d .ru) = true ↔ Edge x ∧ HasRu x d) ∧
    (WordEndings.dayR (day x d (.plain .r)) = true ↔ Edge x ∧ ¬ HasRu x d) := by
  rw [WordEndings.exactDayRu.iff_spec,WordEndings.exactDayR.iff_spec]
  simp only [WordEndings.DayRuSpec,WordEndings.DayRSpec,day,pada_iff,Edge,HasRu,
    ← special_iff]
  by_cases h : x.slot = some 0
  · rw [history_eq x d h]
    cases d <;> simp [h,not_or,and_assoc]
  · simp [h]

/-! Only an actual ru permits the two early u operations. -/

def contact (x : Input) (f : Final) : Hiatus.RSite :=
  ⟨Hiatus.lit .a,
   {x := Hiatus.lit .r,y := onset x,out := .replace [Hiatus.lit .u,onset x]},
   if f = .ru then .ru else .other⟩

def toU (x : Input) (f : Final) :=
  Hiatus.substitute Hiatus.atShort (contact x f) || Hiatus.substitute Hiatus.hash (contact x f)

theorem u_iff (x : Input) (f : Final) (h : Scope x) : toU x f = true ↔ f = .ru := by
  simp only [toU,Bool.or_eq_true,Hiatus.exactRuA.iff_spec,Hiatus.exactRuHash.iff_spec,
    Hiatus.RuA,Hiatus.RuHash,Hiatus.RuSpec,contact]
  by_cases hf : f = .ru <;>
    simp [hf,show Hiatus.ShortA (Hiatus.lit .a) from ⟨rfl,rfl⟩,
      show (Hiatus.lit .r).value = some (.p .r) from rfl,h.2.2]

def render (x : Input) (f : Final) : String :=
  if toU x f && Ru.normal [front x] [right x] then
    if x.first == .p .a && Ru.defaultO [front x] [Ru.spell x.rest] then
      front x ++ "o" ++ Ru.spell x.rest
    else front x ++ "o" ++ right x
  else front x ++ "ar" ++ right x

def merged (x : Input) :=
  front x ++ "o" ++ (if x.first = .p .a then Ru.spell x.rest else right x)

-- connects: Panini.Certified.Hiatus | Panini.Whole.RuGrade | rendered | Preserve plain r or feed the actual u through guṇa and conditional pūrvarūpa.
theorem rendered (x : Input) (h : Scope x) :
    render x .ru = merged x ∧ render x (.plain .r) = front x ++ "ar" ++ right x := by
  simp only [render,Bool.and_eq_true,u_iff x _ h,Ru.grading,Ru.retaining,beq_iff_eq,merged]
  by_cases ha : x.first = .p .a <;> simp [ha]

abbrev Trace := Loss × Final

def finish (x : Input) (d : Loss) : List (Trace × String) :=
  if WordEndings.dayRu (day x d .ru) then [((d,.ru),render x .ru)]
  else if WordEndings.dayR (day x d (.plain .r)) then [((d,.plain .r),render x (.plain .r))]
  else []

def run (x : Input) :=
  if accepts x then (erase x).toList.flatMap (finish x) else []

def Effect (x : Input) (d : Loss) (f : Final) (w : String) :=
  (HasRu x d ∧ f = .ru ∧ w = merged x) ∨
  (¬ HasRu x d ∧ f = .plain .r ∧ w = front x ++ "ar" ++ right x)

def Allows (x : Input) (t : Trace) (w : String) :=
  Domain x ∧ Disappearance x t.1 ∧ Effect x t.1 t.2 w

theorem finish_iff (x : Input) (h : Scope x) (d : Loss) (t : Trace) (w : String) :
    (t,w) ∈ finish x d ↔ Edge x ∧ t.1 = d ∧ Effect x d t.2 w := by
  rcases t with ⟨e,f⟩
  simp only [finish,(rendered x h).1,(rendered x h).2,Effect]
  split
  · obtain ⟨a,b⟩ := (alternatives x d).1.mp ‹_›
    simp [a,b,and_assoc]
  · rename_i noRu
    split
    · obtain ⟨a,b⟩ := (alternatives x d).2.mp ‹_›
      simp [a,b,and_assoc]
    · rename_i noR
      have bad : ¬ Edge x := by
        intro a
        by_cases b : HasRu x d
        · exact noRu ((alternatives x d).1.mpr ⟨a,b⟩)
        · exact noR ((alternatives x d).2.mpr ⟨a,b⟩)
      simp [bad]

-- connects: Panini.Certified.WordEndings | Panini.Certified.Hiatus | run_iff | Derive the precise ru provenance from the same lost su and carry it to the audible junction.
theorem run_iff (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Allows x t w := by
  simp only [run,Allows,Domain]
  split
  · have h := (accepts_iff x).mp ‹_›
    simp only [h,List.mem_flatMap,Option.mem_toList,Option.mem_def,erase_iff,finish_iff x h,
      Edge,true_and]
    constructor
    · rintro ⟨d,k,e,u,v⟩
      subst d
      exact ⟨e,k,v⟩
    · rintro ⟨e,k,v⟩
      exact ⟨_,k,e,rfl,v⟩
  · have h := mt (accepts_iff x).mpr ‹_›
    simp [h]

theorem progress (x : Input) : Domain x ↔ ∃ t w, Allows x t w := by
  constructor
  · intro h
    have obtainLoss : ∃ d, Disappearance x d := by
      by_cases n : Named x
      · exact ⟨.named .luk,.inl ⟨n,rfl⟩⟩
      · exact ⟨.plain,.inr ⟨n,rfl⟩⟩
    obtain ⟨d,k⟩ := obtainLoss
    by_cases u : HasRu x d
    · exact ⟨(d,.ru),merged x,h,k,.inl ⟨u,rfl,rfl⟩⟩
    · exact ⟨(d,.plain .r),_,h,k,.inr ⟨u,rfl,rfl⟩⟩
  · rintro ⟨_,_,h,_,_⟩
    exact h

def grammar : Pass Input Trace String :=
  ⟨Domain,Allows,run,run_iff,progress⟩

/-- Erase the whole trace. The criterion now mentions only the input
analysis and the two possible contact spellings, with no silent
ending history or proposed r provenance left to guess. -/
theorem outputs_iff (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Domain x ∧
      (((¬ Named x ∨ Special x) ∧ w = merged x) ∨
       (Named x ∧ ¬ Special x ∧ w = front x ++ "ar" ++ right x)) := by
  rw [Pass.realizes]
  change (∃ t, Allows x t w) ↔ _
  constructor
  · rintro ⟨⟨d,f⟩,h,k,j⟩
    refine ⟨h,?_⟩
    change Disappearance x d at k
    change Effect x d f w at j
    rcases k with ⟨n,rfl⟩ | ⟨n,rfl⟩
    · rcases j with ⟨u,_,e⟩ | ⟨v,_,e⟩
      · exact .inl ⟨.inr (u.resolve_left (by decide)),e⟩
      · exact .inr ⟨n,fun s => v (.inr s),e⟩
    · rcases j with ⟨_,_,e⟩ | ⟨v,_,_⟩
      · exact .inl ⟨.inl n,e⟩
      · exact (v (.inl rfl)).elim
  · rintro ⟨h,⟨u,e⟩ | ⟨n,v,e⟩⟩
    · by_cases n : Named x
      · exact ⟨(.named .luk,.ru),h,.inl ⟨n,rfl⟩,
          .inl ⟨.inr (u.resolve_left (fun z => z n)),rfl,e⟩⟩
      · exact ⟨(.plain,.ru),h,.inr ⟨n,rfl⟩,.inl ⟨.inl rfl,rfl,e⟩⟩
    · have noRu : ¬HasRu x (.named .luk) := by simp [HasRu,v]
      exact ⟨(.named .luk,.plain .r),h,.inl ⟨n,rfl⟩,.inr ⟨noRu,rfl,e⟩⟩

/-- Fixed acyclic pipeline. All traversals of the two finite phone
lists are structural. At most one loss and one realization survive. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  unfold run
  split
  · cases erase x with
    | none => simp
    | some d =>
      simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      unfold finish
      split <;> simp_all
      split <;> simp
  · simp

theorem productive (x : Input) : Domain x ↔ (run x).length = 1 := by
  have k : Domain x ↔ run x ≠ [] := grammar.productive x
  rw [k]
  have b := bound x
  cases e : run x <;> simp_all

def gives : Input :=
  {first := .p .d,rest := [.p .a,.p .d,.aa,.p .t,.p .i]}

def call : Input :=
  {pre := [.p .d,.ii,.p .r,.p .gh,.aa],gender := .masculine,
   first := .p .a,rest := [.p .t,.p .r,.p .a]}

def night : Input :=
  {inside := true,first := .p .r,rest := [.aa,.p .t,.p .r,.p .a],original := some "rātri"}

example : run gives = [((.named .luk,.plain .r),"ahardadāti")] := by decide +kernel
example : run call = [((.plain,.ru),"dīrghāhotra")] := by decide +kernel
example : run night = [((.named .luk,.ru),"ahorātra")] := by decide +kernel

/-- Hold the audible material fixed and vary only gender in the first
control or lexical history in the second. Both are diagnostic inputs. -/
example : grammar.outputs {call with gender := .neuter} = ["dīrghāharatra"] ∧
    grammar.outputs {night with original := none} = ["aharrātra"] := by decide +kernel

example : run {gives with owner := "han.laṅ"} = [] ∧
    run {gives with slot := none} = [] ∧ run {gives with slot := some 1} = [] ∧
    run {night with inside := false} = [] ∧ run {call with first := .p .k} = [] := by
  decide +kernel

end Panini.Whole.InheritLoss
