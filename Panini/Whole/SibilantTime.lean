import Panini.Whole.CountForm
import Panini.Whole.CountNum
import Panini.Whole.FinalCluster
import Panini.Whole.UniqueRow
import Panini.Certified.Sibilants

/-!
# Four times and four vessels

The two analyses have the same visible catur before the junction.
CountForm uses suc with dvi and tri and TimeEdge ends at pause. Here a
third numeral loses the entire pronounced part of suc after r. The r
belongs to the stem in both readings. The frequency history survives.

Kāśikā 5.4.17–18 on a single agent, an action kind and the exception
to kṛtvasuc, and Nyāsa 5.4.17 on occurrences at different times
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.17.htm

Kāśikā 8.2.23–24 on loss of s after r and priority over ru, 8.3.15
on r before khar, 8.3.41 and the opening examples and verses of 8.3.43
on catur even when the counting affix is lost
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/

Input fixes the numeral catur. For an overt adverb, one token per act,
distinct time indices and an already analysed immediately following
third singular verb. The compound control assumes the analysed
catur + kapālam construction with a regular plural internal sup and
no aluk. Its container and cardinality are checked. No derivation of
the compound analysis, finite verb, outer ending, other numerals,
accent, optional breath variants or later recitation. Continuous IAST.
-/

namespace Panini.Whole.SibilantTime

open Batch Certified
open B115 (Event CountScope)
open B126 (Form)
open PrefixMeanings (Edit)
open Sibilants (lit)

inductive Verb where | make | cook
  deriving DecidableEq

def Verb.root : Verb → String
  | .make => "kṛ"
  | .cook => "pac"

inductive Input where
  | acts (v : Verb) (scope : CountScope) (events : List Event)
  | vessels (count : Nat) (container : RootChanges.Container)

def Domain : Input → Prop
  | .acts v s es => s = .frequency ∧ es.length = 4 ∧ Repetition.Uniform es ∧
      (es.map Event.time).Nodup ∧ ∀ e ∈ es, e.action = v.root
  | .vessels n c => n = 4 ∧ c = .pratipadika

def counting (s : CountScope) (es : List Event) : Repetition.Request :=
  ⟨.catur,4,es,s,0⟩

def suc : Edit := .append .suc

def history : Input → Option Edit
  | .acts .. => some suc
  | .vessels .. => none

def candidates : Input → List (Option Edit)
  | .acts v s es =>
      if decide (es.map Event.time).Nodup && es.all (fun e => e.action == v.root)
      then (Repetition.adverbs (counting s es) [] .first .sg).map some
      else []
  | .vessels n c =>
      if n == 4 && c != .dhatu && RootChanges.internalLuk ⟨.sup .first .pl,c,.luk⟩
      then [none] else []

theorem count_iff (s : CountScope) (es : List Event) (e : Edit) :
    e ∈ Repetition.adverbs (counting s es) [] .first .sg ↔
    s = .frequency ∧ es.length = 4 ∧ Repetition.Uniform es ∧ e = suc := by
  rw [Repetition.retained,Repetition.edits_iff]
  simp [Repetition.Allows, Repetition.Once, Repetition.Many, Repetition.Small,
    Repetition.Dense, Repetition.amount, counting, suc, and_assoc]
  exact fun _ h => by omega

-- connects: Panini.Whole.CountAdverb | Panini.Certified.RootChanges | candidates_iff | Loss of the ordinary sup after a licensed count keeps suc in the history, while internal luk in the cardinal compound leaves no counting affix.
theorem candidates_iff (x : Input) (e : Option Edit) :
    e ∈ candidates x ↔ Domain x ∧ e = history x := by
  cases x with
  | acts v s es =>
    simp only [candidates, List.mem_ite_nil_right, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, beq_iff_eq, List.mem_map, count_iff, Domain, history]
    constructor
    · rintro ⟨⟨a,b⟩,_,⟨c,d,h,rfl⟩,rfl⟩
      exact ⟨⟨c,d,h,a,b⟩,rfl⟩
    · rintro ⟨⟨c,d,h,a,b⟩,rfl⟩
      exact ⟨⟨a,b⟩,suc,⟨c,d,h,rfl⟩,rfl⟩
  | vessels n c =>
    cases c <;> simp [candidates, List.mem_ite_nil_right, RootChanges.exactInternal.iff_spec,
      RootChanges.internalSpec, Domain, history]

theorem single (x : Input) (ok : Domain x) : candidates x = [history x] := by
  apply UniqueRow.singleton _ (fun a => (candidates_iff x a).trans (and_iff_right ok))
  cases x with
  | acts v s es =>
    rw [candidates]
    split
    · rw [Repetition.retained]
      exact (Repetition.order _).1.map some (fun _ _ ne eq => ne (Option.some.inj eq))
    · exact List.nodup_nil
  | vessels n c => rw [candidates]; split <;> simp

theorem rejected (x : Input) (h : ¬Domain x) : candidates x = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun a k => h ((candidates_iff x a).mp k).1

def stem := CountNum.four.map Grammar.Phonemes.to126

/-- The instruction common to dvi, tri and catur is suc. Only its
marker analysis from CountForm is used, never the base dvi. -/
def rs : Option Form := do
  guard (Repetition.approved .two)
  let suffix ← (Repetition.deletion .two).output.mapM Repetition.readPhone
  guard (suffix = ['s'])
  return stem ++ [.p .s]

def expose : Option Edit → Option Form
  | none => some stem
  | some e => do
    guard (e = suc)
    let w ← rs
    let c ← FinalCluster.scan w
    guard (FinalCluster.valid c)
    let r ← FinalCluster.reduce c none
    return r.body ++ [.p r.tip]

def site : FinalCluster.Cluster := ⟨[.p .c,.p .a,.p .t],.p .u,.r,.s⟩

-- connects: Panini.Whole.CountForm | Panini.Whole.FinalCluster | erased | The surviving s of suc forms the rs cluster of caturs. The reduction keeps the original r alone.
theorem erased : expose (some suc) = some stem := by
  have marked : rs = some site.whole := by
    rw [rs, (Repetition.approvals .two).mpr (Repetition.marks .two)]
    rfl
  have good : FinalCluster.valid site = true := by decide
  have h : FinalCluster.reduce site none = some (FinalCluster.shortenedRight site) :=
    (FinalCluster.reduction_iff _ _ ((FinalCluster.valid_iff _).mp good) _).mpr
      (.inr (.inr ⟨by decide,by decide,fun _ => rfl,rfl⟩))
  have scan := (FinalCluster.scan_iff site.whole site).mpr rfl
  simp only [expose, marked, Option.bind_eq_bind, Option.bind_some, scan, good,
    guard, if_true, pure, h]
  rfl

theorem converges (x : Input) : expose (history x) = some stem := by
  cases x
  · exact erased
  · rfl

inductive Next where | karoti | pacati | kapalam
  deriving DecidableEq

def right : Input → Next
  | .acts .make .. => .karoti
  | .acts .cook .. => .pacati
  | .vessels .. => .kapalam

def Next.text : Next → String
  | .karoti => "karoti"
  | .pacati => "pacati"
  | .kapalam => "kapālam"

def onset (y : Next) : Sound :=
  match y.text.toList.head? with
  | some 'k' => .k
  | some 'p' => .p
  | _ => .a

def first (y : Next) : B191.Phone :=
  match onset y with
  | .k => B191.ka
  | .p => B191.pa
  | _ => .vowel .a

def body (w : Form) := FinalCluster.spell w.dropLast

def breath (w : Form) (y : Next) :=
  w.getLast? == some (.p .r) &&
    Pause.visargaRun ⟨(body w).data,.r,.across (first y),(body w).data ++ ['ḥ']⟩

theorem breath_ok (y : Next) : breath stem y = true := by
  rw [breath, Bool.and_eq_true, Pause.exactVisarga.iff_spec]
  refine ⟨rfl,.inl rfl,.inr (.inl ⟨first y,rfl,.inl ?_⟩),rfl⟩
  cases y <;> exact ⟨_,false,rfl⟩

inductive Reading where | retro | keep
  deriving DecidableEq

def Reading.sound : Reading → Sibilants.Letter
  | .retro => lit .«ṣ»
  | .keep => .visarga

def Reading.sign : Reading → String
  | .retro => "ṣ"
  | .keep => "ḥ"

def query (w : Form) (e : Option Edit) (y : Next) (r : Reading) : Sibilants.Word :=
  { c := {Sibilants.propose .visarga (lit (onset y)) r.sound with
            before := w.dropLast.map Sibilants.Letter.plain, after := some (lit .a)}
    entry := FinalCluster.spell w
    following := y.text
    origin := .lexical
    repetitions := e == some suc
    avyaya := e.isSome
    relation := if e.isSome then .interdependent else .compound }

theorem hard (e : Option Edit) (y : Next) (r : Reading) :
    Sibilants.AfterH (query stem e y r).c := by
  refine ⟨⟨rfl,rfl,rfl⟩,?_⟩
  cases y
  · exact .inl (.inl rfl)
  · exact .inr (.inl rfl)
  · exact .inl (.inl rfl)

theorem special (e : Option Edit) (y : Next) (r : Reading) :
    Sibilants.times (query stem e y r) = true ↔ e = some suc := by
  rw [Sibilants.exactTimes.iff_spec]
  constructor
  · intro h
    exact beq_iff_eq.mp h.2.1
  · intro h
    refine ⟨hard ..,beq_iff_eq.mpr h,.inr ⟨rfl,rfl⟩,?_⟩
    cases r
    · exact .inl rfl
    · exact .inr rfl

theorem general (e : Option Edit) (y : Next) (r : Reading) :
    Sibilants.nonSuffix (query stem e y r) = true ↔ r = .retro := by
  rw [Sibilants.exactNonSuffix.iff_spec]
  constructor
  · intro h
    have a := h.2.2.2.2.2.2
    cases r
    · rfl
    · cases a
  · rintro rfl
    exact ⟨hard ..,.inr rfl,by simp [query],by simp [query],
      by change "catur" ≠ "pum"; decide,by change "catur" ≠ "muhus"; decide,rfl⟩

/-- Test applicability once using the shared retroflex outcome. Filtering
the two alternatives by 41 first would incorrectly remove the ḥ of 43. -/
def choose (w : Form) (e : Option Edit) (y : Next) (r : Reading) :=
  if Sibilants.times (query w e y .retro)
  then Sibilants.times (query w e y r)
  else Sibilants.nonSuffix (query w e y r)

def finish (w : Form) (e : Option Edit) (y : Next) :=
  if breath w y then
    ([Reading.retro,.keep].filter (choose w e y)).map fun r =>
      (r,body w ++ r.sign ++ y.text)
  else []

-- connects: Panini.Certified.Pause | Panini.Certified.Sibilants | contact | The same stem r gives visarga before either stop. Only the counting history licenses retention over obligatory ṣ.
theorem contact (e : Option Edit) (y : Next) :
    finish stem e y =
      [(.retro,"catuṣ" ++ y.text)] ++
      (if e = some suc then [(.keep,"catuḥ" ++ y.text)] else []) := by
  have a (r : Reading) : choose stem e y r = true ↔ e = some suc ∨ r = .retro := by
    unfold choose
    by_cases h : e = some suc <;> simp [special,general,h]
  have b : body stem = "catu" := rfl
  simp only [finish, breath_ok, if_true, List.filter_cons, a, b]
  by_cases h : e = some suc <;> simp [h, Reading.sign]

def run (x : Input) := (candidates x).flatMap fun e =>
  (expose e).toList.flatMap fun w => finish w e (right x)

def Counts : Input → Prop
  | .acts .. => True
  | .vessels .. => False

def Legal (x : Input) (r : Reading) (out : String) :=
  Domain x ∧ ((r = .retro ∧ out = "catuṣ" ++ (right x).text) ∨
    (Counts x ∧ r = .keep ∧ out = "catuḥ" ++ (right x).text))

theorem counted (x : Input) : history x = some suc ↔ Counts x := by
  cases x <;> simp [history,Counts]

theorem listing (x : Input) (ok : Domain x) :
    run x = [(.retro,"catuṣ" ++ (right x).text)] ++
      (if history x = some suc then [(.keep,"catuḥ" ++ (right x).text)] else []) := by
  rw [run,single x ok]
  simp [converges,contact]

-- connects: Panini.Whole.Repetition | Panini.Certified.Sibilants | sound_complete | Carry a uniform four-event count through loss of suc to the alternatives at the following verb, contrasted with cardinal catur before kapālam.
-- connects: Panini.Whole.FinalCluster | Panini.Certified.Sibilants | sound_complete | Both readings expose the same r before k, but loss of the counting s must not erase its history.
theorem sound_complete (x : Input) (r : Reading) (out : String) :
    (r,out) ∈ run x ↔ Legal x r out := by
  by_cases ok : Domain x
  · rw [listing x ok]
    by_cases h : history x = some suc
    · simp [Legal, ok, h, (counted x).mp h]
    · simp [Legal, ok, h, mt (counted x).mpr h]
  · simp [run, rejected x ok, Legal, ok]

theorem progress (x : Input) : Domain x ↔ ∃ r w, Legal x r w := by
  exact ⟨fun h => ⟨.retro,_,h,.inl ⟨rfl,rfl⟩⟩,fun ⟨_,_,h⟩ => h.1⟩

def grammar : Pass Input Reading String := ⟨Domain,Legal,run,sound_complete,progress⟩

theorem productive (x : Input) : run x ≠ [] ↔ Domain x := (grammar.productive x).symm

/-- Structural scans over the finite event list, one suffix pass, at most
one cluster reduction, one visarga check and a two-element filter. -/
theorem bound (x : Input) : (run x).length ≤ 2 := by
  by_cases ok : Domain x
  · rw [listing x ok]
    split <;> simp
  · simp [run, rejected x ok]

theorem retention_iff (x : Input) :
    (∃ out, (.keep,out) ∈ run x) ↔ Domain x ∧ Counts x := by
  simp [sound_complete,Legal]

def sample (v : Verb) : List Event := [0,1,2,3].map fun t => ⟨7,v.root,t⟩

/-- The five written forms below occur under Kāśikā 8.3.43. The toy
event records and the rejected alternatives are model controls. -/
theorem attested :
    grammar.outputs (.acts .make .frequency (sample .make)) =
      ["catuṣkaroti","catuḥkaroti"] ∧
    grammar.outputs (.acts .cook .frequency (sample .cook)) =
      ["catuṣpacati","catuḥpacati"] ∧
    grammar.outputs (.vessels 4 .pratipadika) = ["catuṣkapālam"] := by decide

theorem controls :
    run (.acts .cook .frequency (sample .make)) = [] ∧
    run (.acts .cook .nominalActions (sample .cook)) = [] ∧
    run (.acts .make .frequency (⟨8,"kṛ",0⟩ :: (sample .make).tail)) = [] ∧
    run (.acts .cook .frequency (⟨7,"pac",1⟩ :: (sample .cook).tail)) = [] ∧
    run (.vessels 4 .external) = [] ∧
    "catuḥkapālam" ∉ grammar.outputs (.vessels 4 .pratipadika) := by decide

end Panini.Whole.SibilantTime
