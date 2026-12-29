import Panini.RuleExact
import Panini.Batch.B018
import Panini.Batch.B061
import Panini.Batch.B062
import Panini.Batch.B063

/-!
# Exact local actions on the verbal endings

Reading: Kāśikāvṛtti, Puṣpā text, chapter 3, pāda 4. The host
is the particular finite la position, including its ten possible
origins. The pada and triplet coordinates are supplied by agreement.
For replacement rules a cell identifies the still present tiṅ at
that position. A participle or other substitute at that locus is
not a tiṅ. No assertion about which dhātu is entitled to a given
pada, lakāra, or register is made here.

These are tagged local operations. A failure says that this rule
does not license this result. In particular, it is not an assertion
that the ending is absent. Technical replacements retain the markers
in their citations. Sound operations work after removal of the
markers, before independent changes such as jh → ant or loss of hi.
Only the layers needed by each operation are evaluated.

The ten lakāras comprise six ṭit and four ṅit. We refine loṭ by the
register relevant to 88 and liṅ by the wish reading relevant to 104.
Leṭ already denotes the Vedic lakāra. Other modes are not restricted
to a single register. The non-la class represents material outside
the relevant locus, e.g. a nonfinite substitute for the tiṅ rules.
-/

namespace Panini.Certified.AgreementEndings

open Batch
open B062 (Pada Person Number Sounds)

inductive Mode where
  | lat | lit | lut | lrt | letV | lot | lotV
  | lang | ling | wish | lung | lrng | outside
  deriving Repr, DecidableEq

structure Cell where
  mode : Mode
  pada : Pada
  person : Person
  number : Number
  deriving Repr, DecidableEq

structure Ask (α β : Type) where
  input : α
  result : β

def test {α β : Type} [DecidableEq β] (actions : α → List β) (q : Ask α β) : Bool :=
  decide (q.result ∈ actions q.input)

@[simp] theorem test_iff {α β : Type} [DecidableEq β] (actions : α → List β)
    (q : Ask α β) : test actions q = true ↔ q.result ∈ actions q.input :=
  decide_eq_true_iff

def Cell.row (c : Cell) : B061.Pada :=
  if c.pada == .para then .parasmai else .atmane

def Cell.slot (c : Cell) : B061.Slot :=
  match c.person, c.number with
  | .prathama, .sg => .praSg | .prathama, .du => .praDu | .prathama, .pl => .praPl
  | .madhyama, .sg => .madSg | .madhyama, .du => .madDu | .madhyama, .pl => .madPl
  | .uttama, .sg => .uttSg | .uttama, .du => .uttDu | .uttama, .pl => .uttPl

def Cell.name (c : Cell) : String := (B061.basic c.row c.slot).citation

/-- The independent series is indexed arithmetically: the pada chooses
one of two blocks, the person a triplet, and number its offset. -/
def Cell.index (c : Cell) : Nat :=
  let p := match c.person with | .prathama => 0 | .madhyama => 1 | .uttama => 2
  let n := match c.number with | .sg => 0 | .du => 1 | .pl => 2
  (if c.pada = .atma then 9 else 0) + 3 * p + n

theorem indexed (c : Cell) :
    B018.tingNames.toList[c.index]? = some c.name := by
  rcases c with ⟨l,d,p,n⟩
  cases d <;> cases p <;> cases n <;> rfl

def assign (c : Cell) : List String :=
  if c.mode == .outside then [] else [c.name]

def assignment (q : Ask Cell String) : Prop :=
  q.input.mode ≠ .outside ∧ B018.tingNames.toList[q.input.index]? = some q.result

-- coverage: 3.4.78 | exactTing | All eighteen marked replacements of finite la, with pada and triplet order preserved.
-- reading: 3.4.78 | exactTing | Kāśikā under lasya, before any later replacement or it loss | An open la position and independently selected pada, person and number | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
-- connects: Panini.Batch.B061 | Panini.Batch.B018 | exactTing | Agreement-based assignment equals the arithmetic address in the full marked series.
theorem exactTing : RuleExact "3.4.78" (test assign) assignment := by
  constructor
  · intro q
    rw [test_iff, assignment, indexed]
    simp only [assign, beq_iff_eq, Option.some.injEq]
    by_cases h : q.input.mode = .outside <;> simp [h] <;> exact eq_comm
  · exact ⟨⟨⟨.lrng,.atma,.uttama,.pl⟩, "mahiṅ"⟩, rfl⟩
  · exact ⟨⟨⟨.lat,.para,.prathama,.sg⟩, "ti"⟩, rfl⟩

/-! ## Ṭit middle endings

Give the two whole-ending provisions priority over 79. The algorithm
uses the actual technical citation to recognize special endings. For
the other eight or six cells it scans from the right for the last
vowel. The specification addresses cells by agreement features and
uses the independently segmented pre-ṭi material of B062.
-/

def Mode.marker : Mode → Option Char
  | .outside => none
  | .lang | .ling | .wish | .lung | .lrng => some 'ṅ'
  | _ => some 'ṭ'

def Tit (l : Mode) : Prop := l ∈ [.lat,.lit,.lut,.lrt,.letV,.lot,.lotV]

private theorem marker_iff (l : Mode) : l.marker = some 'ṭ' ↔ Tit l := by
  unfold Tit
  cases l <;> decide

def spell (xs : Sounds) : String :=
  String.join (xs.map fun
    | .a => "a" | .aa => "ā" | .i => "i" | .ii => "ī" | .u => "u"
    | .e => "e" | .ai => "ai" | .t => "t" | .th => "th" | .dh => "dh"
    | .jh => "jh" | .s => "s" | .n => "n" | .m => "m" | .v => "v"
    | .h => "h" | .r => "r" | .y => "y")

inductive Middle where
  | ti | thas | perfect
  deriving DecidableEq, Repr

def middle (c : Cell) : Middle × String :=
  if c.name = "thās" then (.thas, "se")
  else if c.mode = .lit ∧ c.name = "ta" then (.perfect, "eś")
  else if c.mode = .lit ∧ c.name = "jha" then (.perfect, "irec")
  else (.ti, String.mk (B061.replaceTi (B061.basic c.row c.slot).text.data))

def middleRun (a : Middle) (q : Ask Cell String) : Bool :=
  q.input.mode.marker == some 'ṭ' && q.input.pada == .atma &&
    middle q.input == (a, q.result)

def middleSpec (a : Middle) (q : Ask Cell String) : Prop :=
  let c := q.input
  Tit c.mode ∧ c.pada = .atma ∧
  match a with
  | .ti =>
    ¬ (c.person = .madhyama ∧ c.number = .sg) ∧
    ¬ (c.mode = .lit ∧ c.person = .prathama ∧ c.number ≠ .du) ∧
    q.result = spell ((B062.ting .atma c.person c.number).front ++ [.e])
  | .thas => c.person = .madhyama ∧ c.number = .sg ∧ q.result = "se"
  | .perfect => c.mode = .lit ∧ c.person = .prathama ∧
    ((c.number = .sg ∧ q.result = "eś") ∨ (c.number = .pl ∧ q.result = "irec"))

theorem middle_exact (a : Middle) (q : Ask Cell String) :
    middleRun a q = true ↔ middleSpec a q := by
  simp only [middleRun, Bool.and_eq_true, beq_iff_eq, marker_iff, middleSpec, and_assoc]
  rcases q with ⟨⟨l,d,p,n⟩,w⟩
  simp only
  cases d with
  | para => simp
  | atma =>
    have e : middle ⟨l,.atma,p,n⟩ =
        if p = .madhyama ∧ n = .sg then (.thas,"se")
        else if l = .lit ∧ p = .prathama ∧ n ≠ .du then
          (.perfect, if n = .sg then "eś" else "irec")
        else (.ti,spell ((B062.ting .atma p n).front ++ [.e])) := by
      by_cases hl : l = .lit
      · subst l; cases p <;> cases n <;> rfl
      · cases p <;> cases n <;> simp only [middle, hl, false_and, if_false] <;> rfl
    rw [e]
    cases a <;> cases p <;> cases n <;> by_cases hl : l = .lit <;> simp [hl, eq_comm]

-- coverage: 3.4.79 | exactTi | Replace the final vowel and any following sounds by e on ṭit middle endings outside whole-ending exceptions.
-- reading: 3.4.79 | exactTi | Kāśikā excludes non-tiṅ substitutes, with thās and perfect ta and jha taken by 80–81 | Finite ending position before replacement, original lakāra, agreement | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
-- connects: Panini.Batch.B061 | Panini.Batch.B062 | exactTi | Scanning the ending backward agrees with the presegmented front plus e.
theorem exactTi : RuleExact "3.4.79" (middleRun .ti) (middleSpec .ti) := by
  exact ⟨middle_exact .ti, ⟨⟨⟨.lrt,.atma,.prathama,.du⟩,"āte"⟩, rfl⟩,
    ⟨⟨⟨.lit,.atma,.prathama,.sg⟩,"te"⟩, rfl⟩⟩

-- coverage: 3.4.80 | exactThas | Replace the whole thās of a ṭit lakāra with se.
-- reading: 3.4.80 | exactThas | Kāśikā carries ṭit and replaces all of thās, in precedence to 79 | Finite ending position, lakāra and agreement | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactThas : RuleExact "3.4.80" (middleRun .thas) (middleSpec .thas) := by
  exact ⟨middle_exact .thas, ⟨⟨⟨.lut,.atma,.madhyama,.sg⟩,"se"⟩, rfl⟩,
    ⟨⟨⟨.lang,.atma,.madhyama,.sg⟩,"se"⟩, rfl⟩⟩

-- coverage: 3.4.81 | exactPerfectMiddle | Perfect middle ta and jha take eś and irec respectively, with markers.
-- reading: 3.4.81 | exactPerfectMiddle | Kāśikā ordered whole substitutions overriding the ṭi replacement | Finite ending position, lakāra and agreement | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactPerfectMiddle : RuleExact "3.4.81" (middleRun .perfect) (middleSpec .perfect) := by
  exact ⟨middle_exact .perfect, ⟨⟨⟨.lit,.atma,.prathama,.pl⟩,"irec"⟩, rfl⟩,
    ⟨⟨⟨.lit,.atma,.prathama,.du⟩,"eś"⟩, rfl⟩⟩


/-! ## The nine replacements and their extension to the present

The marked series is used twice. In liṭ it is obligatory throughout
the active block. In laṭ it supplies one branch of a choice of *pairs*.
For 83 the reading is laṭ as in the sūtra and Kāśikā, despite liṭ in
the short database gloss. The root tags refer to the dhātupāṭha
entries, not to arbitrary strings. An ordinary root can be a homonym.
Any intervening material is what survives at this stage, after luk.
-/

def series : List String :=
  ["ṇal","atus","us","thal","athus","a","ṇal","va","ma"]

theorem activeIndex (c : Cell) (h : c.pada = .para) :
    series[c.index]? = some (B061.perfectActive c.slot).citation := by
  rcases c with ⟨l,d,p,n⟩
  change d = .para at h
  subst d
  cases p <;> cases n <;> rfl

def perfect (c : Cell) : List String :=
  if c.mode == .lit && c.pada == .para then [(B061.perfectActive c.slot).citation] else []

def perfectSpec (q : Ask Cell String) : Prop :=
  q.input.mode = .lit ∧ q.input.pada = .para ∧ series[q.input.index]? = some q.result

-- coverage: 3.4.82 | exactPerfectActive | Each active liṭ cell takes its corresponding member of the nine marked substitutions.
-- reading: 3.4.82 | exactPerfectActive | Kāśikā carries liṭ and pairs two series in order, including both occurrences of ṇal | Finite position with original lakāra and agreement | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactPerfectActive : RuleExact "3.4.82" (test perfect) perfectSpec := by
  constructor
  · intro q
    simp only [test_iff, perfect, Bool.and_eq_true, beq_iff_eq, perfectSpec]
    by_cases h : q.input.pada = .para
    · rw [activeIndex q.input h]
      by_cases g : q.input.mode = .lit <;> simp [g,h] <;> exact eq_comm
    · simp [h]
  · exact ⟨⟨⟨.lit,.para,.madhyama,.du⟩,"athus"⟩, rfl⟩
  · exact ⟨⟨⟨.lit,.para,.madhyama,.sg⟩,"tha"⟩, rfl⟩

structure Present where
  base : B061.Base
  between : List String
  cell : Cell

inductive Choice where
  | know | say

def Choice.root : Choice → B061.Base
  | .know => .vidKnow
  | .say => .bru

def present (k : Choice) (b : Present) : List (String × String) :=
  let c := b.cell
  let slots := match k with
    | .know => B061.slots
    | .say => B061.slots.take 5
  if b.base = k.root ∧ b.between = [] ∧ c.mode = .lat ∧ c.pada = .para ∧
      c.slot ∈ slots then
    (B061.presentActive b.base c.slot).map (fun (stem, e) => (stem, e.citation))
  else []

def presentSpec (k : Choice) (q : Ask Present (String × String)) : Prop :=
  let b := q.input
  let c := b.cell
  b.between = [] ∧ c.mode = .lat ∧ c.pada = .para ∧
  (match k with
   | .know => b.base = .vidKnow
   | .say => b.base = .bru ∧ c.index < 5) ∧
  (q.result = (b.base.text,c.name) ∨
   (q.result.1 = (match k with | .know => "vid" | .say => "āh") ∧
    series[c.index]? = some q.result.2))

private theorem slot_all (c : Cell) : c.slot ∈ B061.slots := by
  generalize c.slot = t
  cases t <;> decide

private theorem first_five (c : Cell) (h : c.pada = .para) :
    c.slot ∈ B061.slots.take 5 ↔ c.index < 5 := by
  rcases c with ⟨l,d,p,n⟩
  change d = .para at h
  subst d
  change (Cell.mk .lat .para p n).slot ∈ B061.slots.take 5 ↔
    (Cell.mk .lat .para p n).index < 5
  cases p <;> cases n <;> decide

theorem present_exact (k : Choice) (q : Ask Present (String × String)) :
    test (present k) q = true ↔ presentSpec k q := by
  rcases q with ⟨⟨b,x,c⟩,⟨r,e⟩⟩
  simp only [test_iff, present, presentSpec]
  by_cases h : c.pada = .para
  · rw [activeIndex c h]
    have hn : c.name = (B061.basic .parasmai c.slot).citation := by
      simp [Cell.name, Cell.row, h]
    by_cases g : x = [] ∧ c.mode = .lat
    · obtain ⟨hx,hl⟩ := g
      cases k <;> cases b <;>
        simp [-List.mem_map, Choice.root, hx, hl, h, slot_all, hn, B061.presentActive,
          B061.Base.text, first_five c h]
      all_goals
        by_cases hc : c.index < 5 <;> simp [-List.mem_map, hc, eq_comm]
    · by_cases hx : x = []
      · have hl : c.mode ≠ .lat := fun f => g ⟨hx,f⟩
        simp [hx,hl]
      · simp [hx]
  · simp [h]

-- coverage: 3.4.83 | exactVid | Directly after vid meaning know, each active present ending may remain or take its corresponding replacement.
-- reading: 3.4.83 | exactVid | Kāśikā vid jñāne, optional in every laṭ parasmaipada slot | Root identity and intervening material at the ending stage, lakāra and agreement | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactVid : RuleExact "3.4.83" (test (present .know)) (presentSpec .know) := by
  exact ⟨present_exact .know,
    ⟨⟨⟨.vidKnow,[],⟨.lat,.para,.uttama,.du⟩⟩,("vid","va")⟩, rfl⟩,
    ⟨⟨⟨.ordinary "vid",[],⟨.lat,.para,.uttama,.du⟩⟩,("vid","va")⟩, rfl⟩⟩

-- coverage: 3.4.84 | exactBru | In the first five active present slots only, keep brū and its ending or change both to āh and the matching perfect ending.
-- reading: 3.4.84 | exactBru | Kāśikā retains the laṭ alternative, with the root substitution inseparable from the ending substitution | Root identity and intervening material at the ending stage, lakāra and agreement | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactBru : RuleExact "3.4.84" (test (present .say)) (presentSpec .say) := by
  exact ⟨present_exact .say,
    ⟨⟨⟨.bru,[],⟨.lat,.para,.madhyama,.du⟩⟩,("āh","athus")⟩, rfl⟩,
    ⟨⟨⟨.bru,[],⟨.lat,.para,.madhyama,.du⟩⟩,("brū","athus")⟩, rfl⟩⟩


/-! ## loṭ and Vedic leṭ, ending-internal edits

Work within the pre-sandhi tiṅ. Initial āṭ and aṭ are outside the
ending body. This distinction matters twice: 93 concerns inherited e
and never e produced by external sandhi, and 95 does not raise the
initial augment. jh is still a single sound in these local rules.
The special hi and ni take precedence over the ordinary i change.

The recognizer dispatches by the requested operation, examines the
sounds at the relevant edge, and runs the B062 transformations.
The independent relation gives the full paradigm positions and the
permitted segmentations. In particular, the sources of the middle
endings are the 79–80 series, including se instead of *the.
-/

inductive Edit where
  | toU | toNi | toAm | afterSV | toAi
  | raiseA | raiseE | loseI | loseS
  deriving Repr, DecidableEq

def dispatch (a : Edit) (l : Mode) (d : Pada) : Bool :=
  let command := l == .lot || l == .lotV
  match a with
  | .toU | .toNi => command && d == .para
  | .toAm | .afterSV | .toAi => command && d == .atma
  | .raiseA | .raiseE => l == .letV && d == .atma
  | .loseI | .loseS => l == .letV && d == .para

def scope (a : Edit) (l : Mode) (d : Pada) : Prop :=
  (if a ∈ [.raiseA,.raiseE,.loseI,.loseS] then l = .letV else l = .lot ∨ l = .lotV) ∧
  d = (if a ∈ [.toU,.toNi,.loseI,.loseS] then .para else .atma)

private theorem dispatch_iff (a : Edit) (l : Mode) (d : Pada) :
    dispatch a l d = true ↔ scope a l d := by
  cases a <;> simp [dispatch, scope]

open B062 (raw middleE beforeE lotPara lotAtma subjPara subjAtma)

def candidates (a : Edit) (p : Person) (n : Number) : List Sounds :=
  let xs := raw .para p n
  let sv := (beforeE p n).getLast? ∈ [some B062.Sound.s, some .v]
  let y := middleE p n
  match a with
  | .toU => if xs.getLast? = some .i ∧ xs ≠ [.s,.i] ∧ xs ≠ [.m,.i]
      then [lotPara p n] else []
  | .toNi => if xs = [.m,.i] then [lotPara p n] else []
  | .toAm => if p ≠ .uttama ∧ ¬ sv then [lotAtma p n] else []
  | .afterSV => if sv then [lotAtma p n] else []
  | .toAi => if p = .uttama then [lotAtma p n] else []
  | .raiseA => if y.head? = some .aa then [subjAtma false p n] else []
  | .raiseE => if y.head? = some .aa then []
      else [subjAtma false p n,subjAtma true p n]
  | .loseI => if xs.getLast? = some .i
      then [subjPara false false p n,subjPara true false p n] else []
  | .loseS => if xs.getLast? = some .s ∧ p = .uttama
      then [subjPara false false p n,subjPara false true p n] else []

def licensed (a : Edit) (p : Person) (n : Number) (w : Sounds) : Prop :=
  let front := (B062.ting .atma p n).front
  let active := (B062.ting .para p n).front
  match a with
  | .toU => p = .prathama ∧ n ≠ .du ∧ w = active ++ [.u]
  | .toNi => p = .uttama ∧ n = .sg ∧ w = [.n,.i]
  | .toAm => (p = .prathama ∨ (p = .madhyama ∧ n = .du)) ∧ w = front ++ [.aa,.m]
  | .afterSV => p = .madhyama ∧
      ((n = .sg ∧ w = [.s,.v,.a]) ∨ (n = .pl ∧ w = [.dh,.v,.a,.m]))
  | .toAi => p = .uttama ∧ w = front ++ [.ai]
  | .raiseA => n = .du ∧
      ((p = .prathama ∧ w = [.ai,.t,.e]) ∨ (p = .madhyama ∧ w = [.ai,.th,.e]))
  | .raiseE =>
      let onset := if p = .madhyama ∧ n = .sg then [.s] else front
      (n ≠ .du ∨ p = .uttama) ∧ (w = onset ++ [.e] ∨ w = onset ++ [.ai])
  | .loseI => (n = .sg ∨ (p = .prathama ∧ n = .pl)) ∧
      (w = active ++ [.i] ∨ w = active)
  | .loseS => p = .uttama ∧ n ≠ .sg ∧
      (w = active ++ [.a,.s] ∨ w = active ++ [.a])

private theorem forms_iff (a : Edit) (p : Person) (n : Number) (w : Sounds) :
    w ∈ candidates a p n ↔ licensed a p n w := by
  cases a <;> cases p <;> cases n <;>
    simp [licensed] <;>
    first
    | exact (List.mem_singleton)
    | exact List.not_mem_nil
    | exact List.mem_cons.trans (or_congr Iff.rfl List.mem_singleton)

def editRun (a : Edit) (q : Ask Cell Sounds) : Bool :=
  let c := q.input
  dispatch a c.mode c.pada && decide (q.result ∈ candidates a c.person c.number)

def editSpec (a : Edit) (q : Ask Cell Sounds) : Prop :=
  let c := q.input
  scope a c.mode c.pada ∧ licensed a c.person c.number q.result

theorem edits_exact (a : Edit) (q : Ask Cell Sounds) :
    editRun a q = true ↔ editSpec a q := by
  simp only [editRun, editSpec, Bool.and_eq_true, dispatch_iff, decide_eq_true_eq, forms_iff]


/-- Commands with a marker consequence. A separate query for 87 asks
for the basic hi substitution and cancellation of inherited pit.
88 authorizes both outcomes of the subsequent metrical option.
In 92 the output is measured with the other ending edits in place
and before augment coalescence. -/
inductive Marked where
  | hi | metrical | first

def registers : Mode → List B062.Register
  | .lot => [.ordinary]
  | .lotV => [.vedic false, .vedic true]
  | _ => []

def markActions (a : Marked) (c : Cell) : List B062.Imperative :=
  let applyReg := fun r => B062.imperative r c.pada c.person c.number
  let rs := registers c.mode
  match a with
  | .hi => if c.name = "sip" then (rs.take 1).map applyReg else []
  | .metrical => if c.name = "sip" ∧ c.mode = .lotV then rs.map applyReg else []
  | .first => if c.person = .uttama then (rs.take 1).map applyReg else []

def IsLot (l : Mode) : Prop := l = .lot ∨ l = .lotV

def markSpec (a : Marked) (q : Ask Cell B062.Imperative) : Prop :=
  let c := q.input
  let x := q.result
  let second := c.pada = .para ∧ c.person = .madhyama ∧ c.number = .sg
  match a with
  | .hi => IsLot c.mode ∧ second ∧ x = ⟨[],[.h,.i],false⟩
  | .metrical => c.mode = .lotV ∧ second ∧
      (x = ⟨[],[.h,.i],false⟩ ∨ x = ⟨[],[.h,.i],true⟩)
  | .first => IsLot c.mode ∧ c.person = .uttama ∧
      x = ⟨[.aa],
        (match c.pada, c.number with
         | .para,.sg => [.n,.i] | .para,.du => [.v,.a] | .para,.pl => [.m,.a]
         | .atma,.sg => [.ai] | .atma,.du => [.v,.a,.h,.ai] | .atma,.pl => [.m,.a,.h,.ai]),
        true⟩

private theorem sip (c : Cell) :
    c.name = "sip" ↔ c.pada = .para ∧ c.person = .madhyama ∧ c.number = .sg := by
  rcases c with ⟨_,d,p,n⟩
  change (Cell.mk .lot d p n).name = "sip" ↔ d = .para ∧ p = .madhyama ∧ n = .sg
  cases d <;> cases p <;> cases n <;> decide

theorem mark_exact (a : Marked) (q : Ask Cell B062.Imperative) :
    test (markActions a) q = true ↔ markSpec a q := by
  rcases q with ⟨⟨l,d,p,n⟩,x⟩
  simp only [test_iff, markActions, markSpec, sip]
  cases a with
  | hi =>
    by_cases h : d = .para ∧ p = .madhyama ∧ n = .sg
    · obtain ⟨rfl,rfl,rfl⟩ := h
      cases l <;> simp [registers,IsLot] <;> rfl
    · simp [h]
  | metrical =>
    by_cases h : d = .para ∧ p = .madhyama ∧ n = .sg
    · obtain ⟨rfl,rfl,rfl⟩ := h
      by_cases hl : l = .lotV <;> simp [hl,registers] <;> rfl
    · simp [h]
  | first =>
    by_cases h : p = .uttama
    · subst p
      by_cases hl : IsLot l
      · rcases hl with rfl | rfl <;> cases d <;> cases n <;>
          simp [registers,IsLot] <;> rfl
      · have hempty : registers l = [] := by cases l <;> simp_all [IsLot,registers]
        simp [hempty,hl]
    · simp [h]

-- coverage: 3.4.86 | exactU | Replace loṭ ending i by u in tip and jhi, preserving the material preceding it.
-- reading: 3.4.86 | exactU | Kāśikā excludes the i of hi and ni and uses the ṭit middle series | Original lakāra and agreement, before changes to jh | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactU : RuleExact "3.4.86" (editRun .toU) (editSpec .toU) := by
  exact ⟨edits_exact .toU, ⟨⟨⟨.lot,.para,.prathama,.pl⟩,[.jh,.u]⟩, rfl⟩,
    ⟨⟨⟨.lot,.para,.uttama,.sg⟩,[.m,.u]⟩, rfl⟩⟩

-- coverage: 3.4.87 | exactHi | Substitute hi for sip in loṭ and cancel its inherited pit marking at the default step.
-- reading: 3.4.87 | exactHi | Kāśikā treats apit as part of the base rule, before the metrical alternative | Original lakāra and agreement, before 88 and later hi loss | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactHi : RuleExact "3.4.87" (test (markActions .hi)) (markSpec .hi) := by
  exact ⟨mark_exact .hi, ⟨⟨⟨.lot,.para,.madhyama,.sg⟩,⟨[],[.h,.i],false⟩⟩, rfl⟩,
    ⟨⟨⟨.lot,.para,.madhyama,.sg⟩,⟨[],[.h,.i],true⟩⟩, rfl⟩⟩

-- coverage: 3.4.88 | exactVedicHi | Metrical loṭ sip permits both pit and apit hi, with the same segmental replacement.
-- reading: 3.4.88 | exactVedicHi | Kāśikā makes only the apit provision optional in chandas | Original lakāra including register and agreement | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactVedicHi : RuleExact "3.4.88" (test (markActions .metrical)) (markSpec .metrical) := by
  exact ⟨mark_exact .metrical, ⟨⟨⟨.lotV,.para,.madhyama,.sg⟩,⟨[],[.h,.i],true⟩⟩, rfl⟩,
    ⟨⟨⟨.lotV,.para,.madhyama,.sg⟩,⟨[],[.s,.i],true⟩⟩, rfl⟩⟩

-- coverage: 3.4.89 | exactNi | The loṭ mip body becomes ni, immune to the usual i change.
-- reading: 3.4.89 | exactNi | Kāśikā takes ni as an exception to replacement by u and loss of i | Lakāra and agreement, body prior to āṭ | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactNi : RuleExact "3.4.89" (editRun .toNi) (editSpec .toNi) := by
  exact ⟨edits_exact .toNi, ⟨⟨⟨.lot,.para,.uttama,.sg⟩,[.n,.i]⟩, rfl⟩,
    ⟨⟨⟨.lot,.para,.uttama,.sg⟩,[.n,.u]⟩, rfl⟩⟩


-- coverage: 3.4.90 | exactAm | Replace loṭ ending e with ām in the three prathama slots and madhyama dual.
-- reading: 3.4.90 | exactAm | Kāśikā default after the ṭit changes, giving way to 91 and 93 | Lakāra and agreement before independent jh and stem operations | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactAm : RuleExact "3.4.90" (editRun .toAm) (editSpec .toAm) := by
  exact ⟨edits_exact .toAm, ⟨⟨⟨.lot,.atma,.madhyama,.du⟩,[.aa,.th,.aa,.m]⟩, rfl⟩,
    ⟨⟨⟨.lot,.atma,.madhyama,.sg⟩,[.s,.aa,.m]⟩, rfl⟩⟩

-- coverage: 3.4.91 | exactSV | After s and v the e of loṭ is replaced respectively by va and am, yielding sva and dhvam.
-- reading: 3.4.91 | exactSV | Kāśikā exception to ām after se and dhve from 79–80 | Original lakāra and agreement at the middle ending step | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactSV : RuleExact "3.4.91" (editRun .afterSV) (editSpec .afterSV) := by
  exact ⟨edits_exact .afterSV, ⟨⟨⟨.lot,.atma,.madhyama,.pl⟩,[.dh,.v,.a,.m]⟩, rfl⟩,
    ⟨⟨⟨.lot,.atma,.madhyama,.sg⟩,[.s,.a,.m]⟩, rfl⟩⟩

-- coverage: 3.4.92 | exactAtPit | All six uttama loṭ endings acquire initial āṭ and are pit.
-- reading: 3.4.92 | exactAtPit | Kāśikā both padas, with body edits including 93 shown separately from the augment | Lakāra and agreement before coalescence | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactAtPit : RuleExact "3.4.92" (test (markActions .first)) (markSpec .first) := by
  exact ⟨mark_exact .first, ⟨⟨⟨.lot,.atma,.uttama,.du⟩,⟨[.aa],[.v,.a,.h,.ai],true⟩⟩, rfl⟩,
    ⟨⟨⟨.lot,.para,.uttama,.du⟩,⟨[.aa],[.v,.a],false⟩⟩, rfl⟩⟩

-- coverage: 3.4.93 | exactAi | Replace the suffixal e of uttama loṭ with ai, preserving the ending onset.
-- reading: 3.4.93 | exactAi | Kāśikā exception to ām, limited to inherited ending e and excluding external guṇa | Lakāra and agreement, before augment coalescence and word sandhi | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactAi : RuleExact "3.4.93" (editRun .toAi) (editSpec .toAi) := by
  exact ⟨edits_exact .toAi, ⟨⟨⟨.lot,.atma,.uttama,.pl⟩,[.m,.a,.h,.ai]⟩, rfl⟩,
    ⟨⟨⟨.lot,.atma,.prathama,.sg⟩,[.t,.ai]⟩, rfl⟩⟩

/-- Input body to 94, taking the two ṭit middle operations into account.
The independent lookup uses .lat as a proxy for the very same 79–80
series, since B061 has no separate leṭ table.
The alternatives 95–98 apply inside that body, independently of length.
The independent verification uses the B061 citation and ṭi algorithm
for the unchanged body and decomposes the proposed result at its head. -/
def letBody (c : Cell) : Sounds :=
  if c.pada = .para then raw .para c.person c.number else middleE c.person c.number

def addA (c : Cell) : List Sounds :=
  if c.mode == .letV then
    [false,true].map fun long => B062.initialA long :: letBody c
  else []

def oldBody (c : Cell) : String :=
  match c.pada with
  | .para => (B061.basic .parasmai c.slot).text
  | .atma => (B061.middle .lat c.slot).text

private theorem body_eq (c : Cell) : spell (letBody c) = oldBody c := by
  rcases c with ⟨l,d,p,n⟩
  cases d <;> cases p <;> cases n <;> rfl

/-- The tail is checked as sounds, not by an ambiguous parse of IAST
(e.g. a sequence a,i cannot be identified with the one sound ai). -/
def letSpec (q : Ask Cell Sounds) : Prop :=
  q.input.mode = .letV ∧
  (q.result.head? = some .a ∨ q.result.head? = some .aa) ∧
  q.result.tail = letBody q.input ∧ spell q.result.tail = oldBody q.input

-- coverage: 3.4.94 | exactInitialA | Leṭ takes either initial aṭ or initial āṭ with no other change at this step.
-- reading: 3.4.94 | exactInitialA | Kāśikā one of two alternative augments, outside the body subject to 95–98 | Vedic leṭ position with supplied pada and agreement, before coalescence | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
-- connects: Panini.Batch.B061 | Panini.Batch.B062 | exactInitialA | The tail after insertion agrees with the earlier active or ṭit middle ending.
theorem exactInitialA : RuleExact "3.4.94" (test addA) letSpec := by
  constructor
  · rintro ⟨c,w⟩
    simp only [test_iff,addA,beq_iff_eq,letSpec,← body_eq]
    by_cases h : c.mode = .letV
    · cases w with
      | nil => simp [h]
      | cons x xs =>
        by_cases heq : xs = letBody c <;> simp [h,heq,B062.initialA]
    · simp [h]
  · exact ⟨⟨⟨.letV,.atma,.prathama,.du⟩,[.aa,.aa,.t,.e]⟩, rfl⟩
  · exact ⟨⟨⟨.letV,.para,.prathama,.sg⟩,[.t,.i,.a]⟩, rfl⟩

-- coverage: 3.4.95 | exactLetA | In leṭ the ā inside the two non-uttama middle dual endings changes to ai, retaining final e.
-- reading: 3.4.95 | exactLetA | Kāśikā targets ending ā and explicitly protects the augment āṭ | Vedic leṭ and agreement with augment outside the ending body | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactLetA : RuleExact "3.4.95" (editRun .raiseA) (editSpec .raiseA) := by
  exact ⟨edits_exact .raiseA, ⟨⟨⟨.letV,.atma,.madhyama,.du⟩,[.ai,.th,.e]⟩, rfl⟩,
    ⟨⟨⟨.letV,.atma,.madhyama,.du⟩,[.aa,.th,.ai]⟩, rfl⟩⟩

-- coverage: 3.4.96 | exactLetE | Outside the two ā changes, leṭ middle ending e may stay or become ai.
-- reading: 3.4.96 | exactLetE | Kāśikā anyatra excludes the domain of 95 and vā licenses both forms | Vedic leṭ and agreement with augment outside the ending body | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactLetE : RuleExact "3.4.96" (editRun .raiseE) (editSpec .raiseE) := by
  exact ⟨edits_exact .raiseE, ⟨⟨⟨.letV,.atma,.uttama,.du⟩,[.v,.a,.h,.ai]⟩, rfl⟩,
    ⟨⟨⟨.letV,.atma,.prathama,.du⟩,[.ai,.t,.ai]⟩, rfl⟩⟩

-- coverage: 3.4.97 | exactLetI | Active leṭ permits retention or loss of the i of tip, jhi, sip and mip.
-- reading: 3.4.97 | exactLetI | Kāśikā carries vā and expressly excludes the middle | Vedic leṭ and agreement, ending body before jh replacement | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactLetI : RuleExact "3.4.97" (editRun .loseI) (editSpec .loseI) := by
  exact ⟨edits_exact .loseI, ⟨⟨⟨.letV,.para,.madhyama,.sg⟩,[.s]⟩, rfl⟩,
    ⟨⟨⟨.letV,.atma,.uttama,.du⟩,[.v,.a,.h]⟩, rfl⟩⟩

-- coverage: 3.4.98 | exactLetS | In uttama leṭ the final s of vas and mas may be retained or deleted.
-- reading: 3.4.98 | exactLetS | Kāśikā carries leṭ and vā and excludes every other person | Vedic leṭ and agreement, ending body before word-final sound changes | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactLetS : RuleExact "3.4.98" (editRun .loseS) (editSpec .loseS) := by
  exact ⟨edits_exact .loseS, ⟨⟨⟨.letV,.para,.uttama,.du⟩,[.v,.a]⟩, rfl⟩,
    ⟨⟨⟨.letV,.para,.prathama,.du⟩,[.t,.a]⟩, rfl⟩⟩


/-! ## The restricted laṅ analogy

Kāśikā on 85 takes the option inherited from 83 as *vyavasthita*.
The surviving shared changes are tām, tam, ta and deletion of s.
Neither the am replacement of mip nor i deletion survives 86–89.
There is no borrowing of a past augment or of jus. This is an analogy
for particular operations on tiṅ, with no change of lakāra. The direct
operations of 99 and 101 below take actual ṅit origins. Their loṭ
effects are accounted for by 85, rather than by calling loṭ ṅit.

The executable comparison uses the two computed ending bodies. It
requires a change to the input, to exclude mere unchanged agreement.
The specification spells out the inherited operations on the five
marked inputs, including the participants of s deletion. For 101 the
ordered pairing is at the agreement level.
-/

inductive Shared where
  | analogy | s | four

def sharedBodies (a : Shared) (p : Person) (n : Number) : List Sounds :=
  let xs := raw .para p n
  let ys := B062.secondary .para p n
  match a with
  | .analogy => if ys = lotPara p n ∧ xs ≠ ys then [ys] else []
  | .s => if B062.elide false true .para p xs ≠ xs then [ys] else []
  | .four => if B062.substituteFour xs ≠ xs then [ys] else []

def sharedRun (a : Shared) (q : Ask Cell Sounds) : Bool :=
  let c := q.input
  let mode := match a with
    | .analogy => c.mode == .lot || c.mode == .lotV
    | _ => c.mode.marker == some 'ṅ'
  mode && c.pada == .para && decide (q.result ∈ sharedBodies a c.person c.number)

def inheritance (a : Shared) (p : Person) (n : Number) (w : Sounds) : Prop :=
  match a with
  | .analogy =>
    match B061.basic .parasmai (Cell.mk .lot .para p n).slot |>.citation with
    | "tas" => w = [.t,.aa,.m]
    | "thas" => w = [.t,.a,.m]
    | "tha" => w = [.t,.a]
    | "vas" | "mas" => w ++ [.s] = raw .para p n
    | _ => False
  | .s => p = .uttama ∧ n ≠ .sg ∧ w ++ [.s] = raw .para p n
  | .four =>
    (p = .prathama ∧ n = .du ∧ w = [.t,.aa,.m]) ∨
    (p = .madhyama ∧ n = .du ∧ w = [.t,.a,.m]) ∨
    (p = .madhyama ∧ n = .pl ∧ w = [.t,.a]) ∨
    (p = .uttama ∧ n = .sg ∧ w = [.a,.m])

private theorem loss (w xs : Sounds) :
    w ∈ [xs] ↔ w ++ [B062.Sound.s] = xs ++ [.s] := by simp

private theorem inherited_iff (a : Shared) (p : Person) (n : Number) (w : Sounds) :
    w ∈ sharedBodies a p n ↔ inheritance a p n w := by
  cases a with
  | analogy =>
    cases p <;> cases n <;> first
    | exact List.mem_singleton
    | exact loss w _
    | exact iff_false_intro List.not_mem_nil
  | _ =>
    cases p <;> cases n <;> simp [inheritance] <;>
      first
      | exact List.mem_singleton
      | exact loss w _
      | exact List.not_mem_nil

def sharedSpec (a : Shared) (q : Ask Cell Sounds) : Prop :=
  let c := q.input
  (match a with
   | .analogy => IsLot c.mode
   | _ => c.mode ∈ [.lang,.ling,.wish,.lung,.lrng]) ∧
    c.pada = .para ∧ inheritance a c.person c.number q.result

private theorem ng_iff (l : Mode) :
    l.marker = some 'ṅ' ↔ l ∈ [.lang,.ling,.wish,.lung,.lrng] := by
  cases l <;> decide

theorem shared_exact (a : Shared) (q : Ask Cell Sounds) :
    sharedRun a q = true ↔ sharedSpec a q := by
  cases a <;> simp only [sharedRun,sharedSpec,IsLot,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,decide_eq_true_eq,and_assoc,ng_iff,inherited_iff]


-- coverage: 3.4.85 | exactAnalogy | Transfer the laṅ body changes of tas, thas, tha, vas and mas to loṭ, with no other inherited change.
-- reading: 3.4.85 | exactAnalogy | Kāśikā restricted analogy after the exceptions of 86–89, excluding past augments and jus | Original lakāra and agreement before jh changes, ending body distinct from āṭ | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
-- connects: Panini.Batch.B061 | Panini.Batch.B062 | exactAnalogy | The nontrivial overlap of secondary and imperative outputs agrees with the specified marked inputs and changes.
theorem exactAnalogy : RuleExact "3.4.85" (sharedRun .analogy) (sharedSpec .analogy) := by
  exact ⟨shared_exact .analogy, ⟨⟨⟨.lot,.para,.madhyama,.du⟩,[.t,.a,.m]⟩, rfl⟩,
    ⟨⟨⟨.lot,.para,.uttama,.sg⟩,[.a,.m]⟩, rfl⟩⟩

-- coverage: 3.4.99 | exactSecondaryS | In all four ṅit lakāras delete the s of uttama vas and mas obligatorily.
-- reading: 3.4.99 | exactSecondaryS | Kāśikā ends the leṭ option, direct ṅit operation with loṭ effects separately covered by 85 | Original lakāra and agreement before later augments | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactSecondaryS : RuleExact "3.4.99" (sharedRun .s) (sharedSpec .s) := by
  exact ⟨shared_exact .s, ⟨⟨⟨.lrng,.para,.uttama,.pl⟩,[.m,.a]⟩, rfl⟩,
    ⟨⟨⟨.ling,.para,.uttama,.du⟩,[.v,.a,.s]⟩, rfl⟩⟩

-- coverage: 3.4.101 | exactSecondaryFour | Replace tas, thas, tha and mip with tām, tam, ta and am respectively for every ṅit origin.
-- reading: 3.4.101 | exactSecondaryFour | Kāśikā ordered substitutions taking precedence over final loss, direct ṅit operation with loṭ effects handled by 85 | Original lakāra and agreement before later augments | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactSecondaryFour : RuleExact "3.4.101" (sharedRun .four) (sharedSpec .four) := by
  exact ⟨shared_exact .four, ⟨⟨⟨.lung,.para,.uttama,.sg⟩,[.a,.m]⟩, rfl⟩,
    ⟨⟨⟨.lang,.para,.madhyama,.du⟩,[.t,.aa,.m]⟩, rfl⟩⟩


/-! ## Residual i and the liṅ exception

The current ending at this interface has passed the contextual
decisions of 109–112 for non-liṅ jhi. Their result, either the original
tiṅ or jus, is upstream data. Even a still original jhi in liṅ is
replaced by 108. The four whole substitutions of 101 are also computed
before testing for final i. Thus 100 does not erroneously produce m
from mi or jh from jus. As with 86 the location is before independent
jh expansion. Later changes of the stem and augments are immaterial.
For 108 the B063 tag .injunction represents every non-benedictive liṅ.
Neither the semantic subdivision nor the school affects its jhi outcome
(B063.lingJus). The same convention applies to .potential below.
-/

structure Pending where
  mode : Mode
  ending : B063.Ending

def optOrigin : Mode → Option B063.Origin
  | .ling => some (.ling .injunction)
  | .wish => some (.ling .blessing)
  | _ => none

def optActions (b : Pending) : List B063.Ending :=
  match optOrigin b.mode, b.ending with
  | some o, .original s =>
    let result := B063.substitute .others o s
    if result = b.ending then [] else [result]
  | _, _ => []

def optSpec (q : Ask Pending B063.Ending) : Prop :=
  (q.input.mode = .ling ∨ q.input.mode = .wish) ∧
  q.input.ending = .original ⟨.parasmai,.third,.pl⟩ ∧ q.result = .jus

private theorem opt_iff (b : Pending) :
    optActions b =
      if (b.mode = .ling ∨ b.mode = .wish) ∧ b.ending = .original B063.jhi
      then [.jus] else [] := by
  rcases b with ⟨l,e⟩
  cases e with
  | jus => cases l <;> rfl
  | original s =>
    by_cases h : s = B063.jhi
    · subst s; cases l <;> rfl
    · cases l <;> simp [optActions,optOrigin,B063.preservesOtherSlots _ _ s h,h]

-- coverage: 3.4.108 | exactLingJus | Replace active jhi by jus in every liṅ, including the benediction.
-- reading: 3.4.108 | exactLingJus | Kāśikā whole replacement takes precedence over ordinary expansion of jh | Original lakāra and current ending before liṅ-specific replacement | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactLingJus : RuleExact "3.4.108" (test optActions) optSpec := by
  constructor
  · intro q
    rw [test_iff,opt_iff]
    unfold optSpec
    rw [← and_assoc]
    unfold B063.jhi
    split <;> rename_i h <;> simp [h]
  · exact ⟨⟨⟨.wish,.original B063.jhi⟩,.jus⟩,rfl⟩
  · exact ⟨⟨⟨.lot,.original B063.jhi⟩,.jus⟩,rfl⟩

def residualI (s : B063.Slot) : List Sounds :=
  let p := match s.person with
    | .third => Person.prathama | .second => .madhyama | .first => .uttama
  let n := match s.count with
    | .sg => Number.sg | .du => .du | .pl => .pl
  let body := B062.substituteFour (raw .para p n)
  if s.pada = .parasmai ∧ body.getLast? = some .i then
    [B062.changeLast .i [] body] else []

def surviving (s : B063.Slot) (w : Sounds) : Prop :=
  (s = ⟨.parasmai,.third,.sg⟩ ∧ w = [.t]) ∨
  (s = ⟨.parasmai,.second,.sg⟩ ∧ w = [.s]) ∨
  (s = B063.jhi ∧ w = [.jh])

theorem surviving_iff (s : B063.Slot) (w : Sounds) :
    w ∈ residualI s ↔ surviving s w := by
  rcases s with ⟨d,p,n⟩
  cases d <;> cases p <;> cases n <;>
    simp [surviving,B063.jhi] <;> first | exact List.mem_singleton | exact List.not_mem_nil

def loseI (b : Pending) : List Sounds :=
  if b.mode.marker = some 'ṅ' ∧ optActions b = [] then
    match b.ending with
    | .original s => residualI s
    | .jus => []
  else []

def loseISpec (q : Ask Pending Sounds) : Prop :=
  q.input.mode ∈ [.lang,.ling,.wish,.lung,.lrng] ∧
    ∃ s, q.input.ending = .original s ∧
      (s = B063.jhi → q.input.mode ≠ .ling ∧ q.input.mode ≠ .wish) ∧ surviving s q.result

-- coverage: 3.4.100 | exactSecondaryI | In ṅit active endings obligatorily delete remaining final i in tip, sip or surviving jhi, excluding mip and jus.
-- reading: 3.4.100 | exactSecondaryI | Kāśikā carries parasmaipada, ṅit and mandatory deletion, with 101 and 108 applied first | Current ending after non-liṅ jus decisions of 109–112, before jh expansion | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
-- connects: Panini.Batch.B063 | Panini.Batch.B062 | exactSecondaryI | Whole-ending replacement controls which bodies survive for final deletion.
theorem exactSecondaryI : RuleExact "3.4.100" (test loseI) loseISpec := by
  constructor
  · rintro ⟨⟨l,e⟩,w⟩
    simp only [test_iff,loseI,opt_iff,loseISpec,ng_iff]
    cases e with
    | jus => simp
    | original s =>
      by_cases hs : s = B063.jhi
      · subst s
        by_cases hl : l = .ling ∨ l = .wish
        · rcases hl with rfl | rfl <;> simp
        · simp only [not_or] at hl
          simp [hl.1,hl.2,surviving_iff]
      · simp [hs,surviving_iff]
  · exact ⟨⟨⟨.lang,.original B063.jhi⟩,[.jh]⟩, rfl⟩
  · exact ⟨⟨⟨.ling,.original B063.jhi⟩,[.jh]⟩, rfl⟩


/-! ## Liṅ augments

At the augment interface we quantify over the body supplied by the
other rules. In particular we need not posit the original jhi when
jus has already replaced it. The first field of the output records
the actual concatenation. The second marks udātta on the augment.
The last field tracks only the special treatment *of the affix*
supplied by 103–104. None does not deny other markers.
-/

structure Host where
  cell : Cell
  body : Sounds

abbrev Augmented := Sounds × Bool × Option B062.Mark

def linSense : Mode → Option B062.Sense
  | .ling => some .potential
  | .wish => some .benediction
  | _ => none

def initial (tag : Option B062.Mark) (h : Host) : List Augmented :=
  let c := h.cell
  match linSense c.mode with
  | none => []
  | some sense =>
    let x := { B062.ling sense c.pada c.person c.number with body := h.body }
    if x.affixMark = tag then [(x.sounds,x.highAugment,x.affixMark)] else []

def augSpec (tag : Option B062.Mark) (q : Ask Host Augmented) : Prop :=
  let c := q.input.cell
  let w := q.input.body
  match tag with
  | none => (c.mode = .ling ∨ c.mode = .wish) ∧ c.pada = .atma ∧
      q.result = (.s :: .ii :: .y :: w,false,none)
  | some .ng => c.mode = .ling ∧ c.pada = .para ∧
      q.result = (.y :: .aa :: .s :: w,true,some .ng)
  | some .k => c.mode = .wish ∧ c.pada = .para ∧
      q.result = (.y :: .aa :: .s :: w,true,some .k)

theorem aug_exact (tag : Option B062.Mark) (q : Ask Host Augmented) :
    test (initial tag) q = true ↔ augSpec tag q := by
  rcases q with ⟨⟨⟨l,d,p,n⟩,w⟩,x⟩
  rw [test_iff]
  by_cases h : l = .ling ∨ l = .wish
  · rcases h with rfl | rfl <;> cases d <;> rcases tag with _ | (_|_) <;>
      simp [augSpec] <;> first | exact List.mem_singleton | exact List.not_mem_nil
  · have h' : linSense l = none := by cases l <;> simp_all [linSense]
    rw [not_or] at h
    rcases tag with _ | (_|_) <;> simp [augSpec, initial, h',h.1,h.2]

-- coverage: 3.4.102 | exactSiyut | Prefix sīy to liṅ endings outside the active exception, in both ordinary and benedictive use.
-- reading: 3.4.102 | exactSiyut | Kāśikā initial sīyuṭ giving way to yāsuṭ in parasmaipada, independent of internal suṭ | Original lakāra and agreement with the ending body at insertion | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactSiyut : RuleExact "3.4.102" (test (initial none)) (augSpec none) := by
  exact ⟨aug_exact none,
    ⟨⟨⟨⟨.wish,.atma,.prathama,.pl⟩,[.r,.a,.n]⟩,([.s,.ii,.y,.r,.a,.n],false,none)⟩,rfl⟩,
    ⟨⟨⟨⟨.wish,.atma,.prathama,.pl⟩,[.r,.a,.n]⟩,([.r,.a,.n,.s,.ii,.y],false,none)⟩,rfl⟩⟩

-- coverage: 3.4.103 | exactYasut | Outside benediction, prefix high yās to active liṅ and give the affix ṅit treatment.
-- reading: 3.4.103 | exactYasut | Kāśikā assigns udātta to the augment and ṅit to the affix, subject to 104 | Lakāra with sense and agreement, body at insertion | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactYasut : RuleExact "3.4.103" (test (initial (some .ng))) (augSpec (some .ng)) := by
  exact ⟨aug_exact (some .ng),
    ⟨⟨⟨⟨.ling,.para,.prathama,.pl⟩,[.u,.s]⟩,([.y,.aa,.s,.u,.s],true,some .ng)⟩,rfl⟩,
    ⟨⟨⟨⟨.wish,.para,.prathama,.pl⟩,[.u,.s]⟩,([.y,.aa,.s,.u,.s],true,some .ng)⟩,rfl⟩⟩

-- coverage: 3.4.104 | exactWish | Benediction retains initial high yās in active liṅ and gives the affix kit treatment in place of ṅit.
-- reading: 3.4.104 | exactWish | Kāśikā retains parasmaipada and udātta and assigns kit to the affix | Lakāra with sense and agreement, body at insertion | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactWish : RuleExact "3.4.104" (test (initial (some .k))) (augSpec (some .k)) := by
  exact ⟨aug_exact (some .k),
    ⟨⟨⟨⟨.wish,.para,.prathama,.pl⟩,[.u,.s]⟩,([.y,.aa,.s,.u,.s],true,some .k)⟩,rfl⟩,
    ⟨⟨⟨⟨.wish,.para,.prathama,.pl⟩,[.u,.s]⟩,([.y,.aa,.s,.u,.s],false,some .k)⟩,rfl⟩⟩


/-! ## Internal liṅ operations

The iṭ of 106 is the tiṅ member, not the homophonous augment. Following
Kāśikā, the t in at is for pronunciation. The suṭ of 107 belongs to
the dental stop itself, even when preceded by ā in the same ending.
We show the body before subsequent sound changes, including s loss.
-/

inductive Internal where
  | ran | shortA | insertS

def edits (a : Internal) (d : Pada) (p : Person) (n : Number) : List Sounds :=
  let old := raw d p n
  let base := if d = .para ∧ p = .prathama ∧ n = .pl then [B062.Sound.u,.s]
    else B062.lingBase d p n
  match a with
  | .ran => if old = [.jh,.a] then [base] else []
  | .shortA => if old = [.i] then [base] else []
  | .insertS => if B062.sut base = base then [] else [B062.sut base]

def inside (a : Internal) (d : Pada) (p : Person) (n : Number) (w : Sounds) : Prop :=
  match a with
  | .ran => d = .atma ∧ p = .prathama ∧ n = .pl ∧ w = [.r,.a,.n]
  | .shortA => d = .atma ∧ p = .uttama ∧ n = .sg ∧ w = [.a]
  | .insertS =>
    match d,p,n with
    | .para,.prathama,.sg => w = [.s,.t]
    | .para,.prathama,.du => w = [.s,.t,.aa,.m]
    | .para,.madhyama,.du => w = [.s,.t,.a,.m]
    | .para,.madhyama,.pl => w = [.s,.t,.a]
    | .atma,.prathama,.sg => w = [.s,.t,.a]
    | .atma,.prathama,.du => w = [.aa,.s,.t,.aa,.m]
    | .atma,.madhyama,.sg => w = [.s,.th,.aa,.s]
    | .atma,.madhyama,.du => w = [.aa,.s,.th,.aa,.m]
    | _,_,_ => False

theorem edits_iff (a : Internal) (d : Pada) (p : Person) (n : Number) (w : Sounds) :
    w ∈ edits a d p n ↔ inside a d p n w := by
  cases a <;> cases d <;> cases p <;> cases n <;> simp [inside] <;>
    first | exact List.mem_singleton | exact List.not_mem_nil

def innerRun (a : Internal) (q : Ask Cell Sounds) : Bool :=
  let c := q.input
  (linSense c.mode).isSome && decide (q.result ∈ edits a c.pada c.person c.number)

def innerSpec (a : Internal) (q : Ask Cell Sounds) : Prop :=
  let c := q.input
  (c.mode = .ling ∨ c.mode = .wish) ∧ inside a c.pada c.person c.number q.result

theorem inner_exact (a : Internal) (q : Ask Cell Sounds) :
    innerRun a q = true ↔ innerSpec a q := by
  have sense (l : Mode) : (linSense l).isSome = true ↔ l = .ling ∨ l = .wish := by
    cases l <;> decide
  simp only [innerRun,innerSpec,Bool.and_eq_true,sense,decide_eq_true_eq,edits_iff]

-- coverage: 3.4.105 | exactRan | In liṅ replace middle jha with ran, preventing the ordinary jh expansion.
-- reading: 3.4.105 | exactRan | Kāśikā all liṅ senses, body distinct from initial sīyuṭ | Original lakāra and agreement before jh changes | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactRan : RuleExact "3.4.105" (innerRun .ran) (innerSpec .ran) := by
  exact ⟨inner_exact .ran,⟨⟨⟨.wish,.atma,.prathama,.pl⟩,[.r,.a,.n]⟩,rfl⟩,
    ⟨⟨⟨.wish,.para,.prathama,.pl⟩,[.r,.a,.n]⟩,rfl⟩⟩

-- coverage: 3.4.106 | exactShortA | Replace liṅ middle singular uttama iṭ with short a alone.
-- reading: 3.4.106 | exactShortA | Kāśikā excludes the augment iṭ and treats t of at as pronunciation only | Original lakāra and agreement, tiṅ body distinct from augments | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactShortA : RuleExact "3.4.106" (innerRun .shortA) (innerSpec .shortA) := by
  exact ⟨inner_exact .shortA,⟨⟨⟨.ling,.atma,.uttama,.sg⟩,[.a]⟩,rfl⟩,
    ⟨⟨⟨.ling,.atma,.uttama,.sg⟩,[.a,.t]⟩,rfl⟩⟩

-- coverage: 3.4.107 | exactSut | Insert suṭ immediately before t or th within liṅ endings, retaining any preceding ā.
-- reading: 3.4.107 | exactSut | Kāśikā targets the dental itself in either pada, independently of the ending-initial augment | Original lakāra and agreement, after whole replacements and before s loss | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactSut : RuleExact "3.4.107" (innerRun .insertS) (innerSpec .insertS) := by
  exact ⟨inner_exact .insertS,⟨⟨⟨.wish,.atma,.madhyama,.du⟩,[.aa,.s,.th,.aa,.m]⟩,rfl⟩,
    ⟨⟨⟨.wish,.atma,.madhyama,.du⟩,[.s,.aa,.th,.aa,.m]⟩,rfl⟩⟩

end Panini.Certified.AgreementEndings

