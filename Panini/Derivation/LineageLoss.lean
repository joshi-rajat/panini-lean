import Panini.Batch.B031
import Panini.Batch.B067
import Panini.Batch.B068
import Panini.Batch.B070
import Panini.Batch.B071
import Panini.Batch.B077
import Panini.Batch.B078
import Panini.Batch.B158
import Panini.Derivation.AngaChange

/-!
# Losing the lineage affix or inheriting its stem?

For Agastya and Kuṇḍinī distinguish two readings of the same input.
We name masculine gotra bearers, or form a masculine adjective for
their pupils. In the second reading the source genitive and the pupils
have separate numbers. Count the referents of each, with no collective,
younger, feminine or honorific reading. The inflections are ordinary
and shown in IAST at pause. The initial lexical choices (ṛṣi aṇ for
Agastya and Garga-group yañ for Kuṇḍinī) are supplied as in the Kāśikā.
The marker c on kuṇḍinac concerns accent and leaves no visible segment.

The Nyāsa on 2.4.70 explains why the replacement depends on luk. A
vowel-initial continuation protects the gotra affix and therefore also
prevents the replacement. This matters to the resulting spelling for
one of these two lineages. We test that claim before and after inflection.
Numbers in the fourth chapter follow the project's edition.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.70.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.89.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.111.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.114.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.149.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.151.htm
-/

namespace Panini.Derivation.LineageLoss

open Batch Grammar Integration
open B063 (Count Case)
open B031 (Action)

inductive Line where
  | agastya | kundini
  deriving Repr, DecidableEq

def Line.source : Line → String
  | .agastya => "agastya"
  | .kundini => "kuRqinI"

def Line.founder : Line → B031.Founder
  | .agastya => .agastya
  | .kundini => .kundini

def Line.inner : Line → B067.Affix
  | .agastya => .aN
  | .kundini => .yaNj

def number : Count → B031.Num
  | .sg => .sg
  | .du => .du
  | .pl => .pl

/-- SLP1 internally. The exceptional residues from B031 are in IAST. -/
private def fromResidue (s : String) : String :=
  String.mk (s.toList.map fun c => match c with
    | 'ṇ' => 'R' | 'ḍ' => 'q' | x => x)

def iast (s : String) : String :=
  String.mk (s.toList.flatMap fun c => match c with
    | 'R' => ['ṇ'] | 'q' => ['ḍ'] | 'A' => ['ā'] | 'I' => ['ī']
    | 'O' => ['a','u'] | x => [x])

def Line.inherited (l : Line) : String :=
  B077.attach l.source (if l.inner = .aN then .aN else .yaY)

def Line.actions (l : Line) (n : Count) : List Action :=
  B031.gotraActions l.founder (number n) false

def base? (l : Line) (n : Count) : Action → Option String
  | .keep => some l.inherited
  | .luk => (B031.exceptionalResidue l.founder (number n)).map fromResidue
  | _ => none

def Line.residue : Line → String
  | .agastya => "agasti"
  | .kundini => "kuṇḍina"

def stem (l : Line) (n : Count) : List String :=
  ((l.actions n).filterMap (base? l n)).map iast

-- connects: Panini.Batch.B031 | Panini.Batch.B077 | residual | Plural loss replaces the part left after the affix, whereas the surviving suffix gives the graded stem.
-- coverage: 2.4.70 | residual | Only the plural gotra bearers show the special agasti and kuṇḍina residues. Both other numbers retain the original affix.
theorem residual (l : Line) (n : Count) :
    l.actions n = [if n = .pl then .luk else .keep] ∧
    stem l n = [if n = .pl then l.residue else iast l.inherited] ∧
    iast l.inherited = (if l = .agastya then "āgastya" else "kauṇḍinya") := by
  cases l <;> cases n <;> decide

/-! ## Direct forms for the bearers

Only agasti in the plural enters the short-i branch. As in AngaChange
we inspect the vowel and ending before the junction. Masculine śas
uses the long i and n, unlike the guṇa and ay of jas.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.103.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.109.htm
-/

inductive Direct where
  | nom | acc
  deriving Repr, DecidableEq

def Direct.row : Direct → Case
  | .nom => .nom
  | .acc => .acc

def directForms (c : Direct) (n : Count) (s : String) : List String :=
  if s.toList.getLast? == some 'i' && n == .pl then
    let b := s.dropRight 1
    match c with
    | .nom => AngaChange.decline b .masc n
    | .acc => (B176.decline (.short b .i .masc) .accPlural).flatMap fun f =>
      if f.last = "i" ∧ f.ending = "as" ∧ f.aug = "" then
        (B128.nominal .i .short .shas .masc .ordinary).map fun t =>
          f.base ++ AngaChange.iast t
      else []
  else (Retroflex.base? s).toList.flatMap (fun b => Paradigm.forms b .masc c.row n)

def bearers (l : Line) (k : Nat) (c : Direct) : List String :=
  (NumberCase.number? k).toList.flatMap fun n => (stem l n).flatMap (directForms c n)

def Line.plural : Line → Direct → String
  | .agastya, .nom => "agastayaḥ"
  | .agastya, .acc => "agastīn"
  | .kundini, .nom => "kuṇḍināḥ"
  | .kundini, .acc => "kuṇḍinān"

-- connects: Panini.Batch.B031 | Panini.Derivation.AngaChange | plural_forms | The first exceptional residue alone feeds the short-i nominative plural.
-- connects: Panini.Batch.B176 | Panini.Batch.B128 | plural_forms | The two as endings of agasti differ before the junction, and only masculine śas gives long ī followed by n.
-- coverage: 2.4.70 | plural_forms | Exceptional plural residues select different stem paradigms in both direct rows.
-- coverage: 7.3.109 | plural_forms | In the agasti residue jas alone triggers guṇa, leading to agastayaḥ at pause.
-- coverage: 6.1.103 | plural_forms | Masculine śas in the short-i branch yields agastīn.
theorem plural_forms (l : Line) (c : Direct) (k : Nat) (h : 3 ≤ k) :
    bearers l k c = [l.plural c] := by
  rw [bearers, (NumberCase.count_iff k).2.2.2.mpr h]
  cases l <;> cases c <;> decide


-- connects: Panini.Integration.NumberCase | Panini.Derivation.AngaChange | direct_inverse | The observed plural word itself recovers the row and the threshold for the source count.
theorem direct_inverse (l : Line) (k : Nat) (c d : Direct) :
    l.plural d ∈ bearers l k c ↔ 3 ≤ k ∧ d = c := by
  match k with
  | 0 | 1 | 2 => cases l <;> cases c <;> cases d <;> decide
  | j + 3 =>
    rw [plural_forms _ _ _ (by omega), and_iff_right (show 3 ≤ j + 3 by omega)]
    cases l <;> cases c <;> cases d <;> decide

theorem direct_ambiguity (l : Line) (k : Nat) :
    (∃ w ∈ bearers l k .nom, w ∈ bearers l k .acc) ↔ k = 2 := by
  match k with
  | 0 => simp [bearers,show NumberCase.number? 0 = none from rfl]
  | 1 =>
    have h (f : Line) :
        bearers f 1 .nom = [(iast f.inherited).dropRight 1 ++ "aḥ"] ∧
        bearers f 1 .acc = [iast f.inherited ++ "m"] := by cases f <;> decide
    simp only [(h l).1,(h l).2,List.mem_singleton,exists_eq_left]
    cases l <;> decide
  | 2 =>
    have h (f : Line) (c : Direct) :
        bearers f 2 c = [(iast f.inherited).dropRight 1 ++ "au"] := by
      cases f <;> cases c <;> decide
    simp [h]
  | j + 3 =>
    rw [plural_forms _ _ _ (by omega)]
    simp [direct_inverse]

/-! ## Lookahead on the pupil reading

The two candidate endings are cha with initial ī after substitution
and aṇ with initial a. Check each candidate at its proper locus for
the prohibition on gotra luk. Then select again on the resulting base.
Accept only a self-consistent choice. Kaṇvādi membership in this sample
is the additional lexical fact about the Kuṇḍinī yañ formation given
by the Kāśikā on 2.4.70. Without that history use the first vowel test.

The separate comparison called premature commits to the first action
before this lookahead. It is a diagnostic of that ordering error.
-/

inductive Outer where
  | cha | an
  deriving DecidableEq, Repr

def Outer.rule : Outer → Nat
  | .cha => 42114
  | .an => 42111

def Outer.initial : Outer → Sound
  | .cha => .i
  | .an => .a

def choose (l : Line) (a : Action) (s : String) : Outer :=
  if l = .kundini ∧ a = .keep then .an
  else if .cha ∈ B078.basic s.toList .nonPlace then .cha else .an

/-- Test a hypothetical continuation after the first luk proposal.
The rule number codes its locus, not a claim that it is applicable.
The initial sound is supplied after the relevant substitutions. -/
def inspectAt (l : Line) (a : Action) (r : Nat) (x : Sound) : Action :=
  let history := B067.visible r x (.gotra l.inner (a == .luk)) []
  if history = [] then .luk else .keep

def inspect (l : Line) (a : Action) (o : Outer) : Action :=
  inspectAt l a o.rule o.initial

def before (l : Line) (n : Count) (r : Nat) (x : Sound) : List String :=
  ((l.actions n).filterMap fun p => base? l n (inspectAt l p r x)).map iast

-- connects: Panini.Batch.B031 | Panini.Batch.B067 | residue_iff | Read the actual residue to infer both the original number and the failure of the following suffix to protect the gotra.
-- coverage: 2.4.70 | residue_iff | A residue is authorized exactly on the surviving plural luk branch of the two lineages.
-- coverage: 4.1.89 | residue_iff | The vowel and scope tests jointly block replacement as well as disappearance.
theorem residue_iff (l : Line) (n : Count) (r : Nat) (x : Sound) :
    l.residue ∈ before l n r x ↔
      n = .pl ∧ ¬ ((41083 < r ∧ r < 44002) ∧ x ∈ decode .a 4) := by
  rw [← B067.contact_iff]
  cases hv : B067.vowelContact r x <;>
    simp only [before,(residual l n).1, inspectAt, B067.visible,hv] <;>
    cases l <;> cases n <;> decide

/-- The lexical y is tested on Agastya before the inherited aṇ grade.
For Kuṇḍinī the relevant y comes from yañ itself. Both tests use the
boundary just before a vowel-initial suffix. -/
def addOuter (l : Line) (a : Action) (s : String) (o : Outer) : String :=
  let next := if o = .cha then B158.Tad.cha else .other
  let body := match l, a with
    | .agastya, .keep =>
      B077.strengthen (B158.yaEdit .lexical (.tad next) l.source.toList)
    | .kundini, .keep => B158.yaEdit .patronymic (.tad next) s.toList
    | _, _ => s.toList
  iast (B077.attach (String.mk body) (if o = .cha then .cha else .aN))

structure Trace where
  source : String
  proposed : Action
  actual : Action
  base : String
  outer : Outer
  stem : String
  deriving Repr, DecidableEq

/-- Keep the source citation for history, but remove it from the base. -/
def realize (l : Line) (n : Count) (proposal actual : Action) : Option Trace := do
  let citation := B063.sup .gen n
  let inner := B031.internal .inPratipadika (.sup .gen (number n))
  let s ← base? l n actual
  let b := s ++ String.join (inner.visible citation)
  let o := choose l actual b
  return ⟨citation, proposal, actual, iast b, o, addOuter l actual b o⟩

def trial (l : Line) (n : Count) (proposal : Action) (o : Outer) : Option Trace := do
  let t ← realize l n proposal (inspect l proposal o)
  guard (t.outer = o)
  return t

def derivations (l : Line) (n : Count) : List Trace :=
  (l.actions n).flatMap fun a => [Outer.cha,.an].filterMap (trial l n a)

def premature (l : Line) (n : Count) : List Trace :=
  (l.actions n).filterMap fun a => realize l n a a

def Line.outer : Line → Outer
  | .agastya => .cha
  | .kundini => .an

def Line.pupil : Line → String
  | .agastya => "āgastīya"
  | .kundini => "kauṇḍina"

-- connects: Panini.Batch.B031 | Panini.Batch.B067 | inherits | A proposed plural luk is blocked in both continuations, but the internal sup still disappears.
-- connects: Panini.Batch.B078 | Panini.Batch.B158 | inherits | After restoration, the vṛddha test and its exception feed two different y loss rules.
-- coverage: 4.1.89 | inherits | Before either surviving vowel-initial pupil suffix retain the gotra affix, preventing both special replacements.
-- coverage: 2.4.71 | inherits | Remove the internal genitive ending of every number while keeping its citation in the trace.
-- coverage: 4.2.111 | inherits | On the Kuṇḍinī yañ formation, Kaṇvādi membership overrides the otherwise available cha with aṇ.
-- coverage: 4.2.114 | inherits | Vṛddha āgastya selects cha on the restored base.
-- coverage: 6.4.149 | inherits | The lexical y of Agastya is lost in the cha formation āgastīya.
-- coverage: 6.4.151 | inherits | The postconsonantal patronymic y of kauṇḍinya disappears before non-ā-initial aṇ.
theorem inherits (l : Line) (n : Count) :
    derivations l n =
      [⟨B063.sup .gen n, if n = .pl then .luk else .keep, .keep,
        iast l.inherited, l.outer, l.pupil⟩] := by
  cases l <;> cases n <;> decide


def Line.early : Line → String
  | .agastya => "āgasta"
  | .kundini => "kauṇḍina"

theorem early_result (l : Line) (n : Count) :
    premature l n = if n = .pl then
      [⟨B063.sup .gen n, .luk, .luk, l.residue, .an, l.early⟩]
    else derivations l n := by
  cases l <;> cases n <;> decide

theorem trace_difference (l : Line) (n : Count) :
    premature l n ≠ derivations l n ↔ n = .pl := by
  rw [early_result]
  cases n <;> simp [inherits]

/-! ## Outer case and number

A change of source count should not change the pupils' number.
An explicit check of the final short a precedes each inflection.
No external sandhi with the noun for the pupils is applied.
-/

def spell (ds : Count → List Trace) (k : Nat) (c : Case) (m : Nat) : List String :=
  (NumberCase.number? k).toList.flatMap fun source =>
    (ds source).flatMap fun t => ((Paradigm.derive? t.stem .masc c m).getD [])

def pupils (l : Line) := spell (derivations l)
def comparison (l : Line) := spell (premature l)

def Line.body : Line → String
  | .agastya => "āgastīy"
  | .kundini => "kauṇḍin"

-- connects: Panini.Batch.B067 | Panini.Grammar.Paradigm | pupil_forms | Blocking gotra loss prevents source plurality from affecting the outer inflection.
theorem pupil_forms (l : Line) (k : Nat) (c : Case) (m : Nat) :
    pupils l k c m = if k = 0 then [] else
      (NumberCase.number? m).toList.flatMap (Paradigm.forms l.body .masc c) := by
  have hb : Retroflex.base? l.pupil = some l.body := by cases l <;> decide
  unfold pupils spell
  cases h : NumberCase.number? k with
  | none => simp [(NumberCase.count_iff k).1.mp h]
  | some n =>
    have hk : k ≠ 0 := by rintro rfl; contradiction
    cases hm : NumberCase.number? m <;>
      simp [inherits, Paradigm.derive?, hb, hk, hm]

-- connects: Panini.Integration.NumberCase | Panini.Grammar.Paradigm | pupils_empty | Both the source and target counts must be positive, with no other failures on these stems.
theorem pupils_empty (l : Line) (k : Nat) (c : Case) (m : Nat) :
    pupils l k c m = [] ↔ k = 0 ∨ m = 0 := by
  rw [pupil_forms, ← (NumberCase.count_iff m).1]
  by_cases h : k = 0 <;> cases NumberCase.number? m <;>
    simp [h, Paradigm.forms_ne_nil]

theorem comparison_forms (l : Line) (k : Nat) (c : Case) (m : Nat) :
    comparison l k c m = if 3 ≤ k ∧ l = .agastya then
       (NumberCase.number? m).toList.flatMap (Paradigm.forms "āgast" .masc c)
    else pupils l k c m := by
  by_cases h : 3 ≤ k
  · have hk : k ≠ 0 := by omega
    rw [pupil_forms, if_neg hk]
    have hb : Retroflex.base? l.early =
        some (if l = .agastya then "āgast" else l.body) := by cases l <;> decide
    unfold comparison spell
    simp only [(NumberCase.count_iff k).2.2.2.mpr h, early_result, Paradigm.derive?, hb]
    cases hm : NumberCase.number? m <;> cases l <;> simp [h,hb]
  · rw [if_neg (fun e => h e.1)]
    unfold comparison pupils spell
    cases he : NumberCase.number? k with
    | none => rfl
    | some n =>
      have ne : n ≠ .pl := by
        rintro rfl
        exact h ((NumberCase.count_iff k).2.2.2.mp he)
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, early_result, if_neg ne]

private theorem separated (c : Case) (n : Count) {w : String}
    (hw : w ∈ Paradigm.forms "āgastīy" .masc c n) :
    w ∉ Paradigm.forms "āgast" .masc c n := by
  have disjoint (d : Case) (u : Count) :
      (Paradigm.forms "āgastīy" .masc d u).any
        (Paradigm.forms "āgast" .masc d u).contains = false := by
    cases d <;> cases u <;> decide
  intro h
  have he := List.any_eq_true.mpr ⟨w,hw,List.contains_iff_mem.mpr h⟩
  rw [disjoint] at he
  contradiction

-- connects: Panini.Batch.B031 | Panini.Grammar.Paradigm | audible_iff | Precisely one of the two premature plural replacements is detectable from any pupil word at fixed outer case and count.
-- coverage: 2.4.70 | audible_iff | On both lineages the special replacement depends on luk. In the Kuṇḍinī sample an erroneous replacement would leave the same pupil spelling.
-- coverage: 4.1.89 | audible_iff | Protecting Agastya's gotra aṇ makes an observable difference to every pupil cell when the source is plural.
theorem audible_iff (l : Line) (k : Nat) (c : Case) (m : Nat) {w : String}
    (hw : w ∈ pupils l k c m) :
    w ∉ comparison l k c m ↔ 3 ≤ k ∧ l = .agastya := by
  rw [comparison_forms]
  split
  · rename_i h
    refine iff_of_true ?_ h
    rcases h with ⟨h,rfl⟩
    rw [pupil_forms, if_neg (show k ≠ 0 by omega)] at hw
    cases hm : NumberCase.number? m with
    | none => simp
    | some n =>
      simp [hm] at hw
      simpa using separated c n hw
  · rename_i h
    simp [h,hw]


/-! ## Independent names and paired names

The Kāśikā pairs Tika with Kitava and puts Paṇḍāraka and Aṇḍāraka in
the optional class. The latter pair is the B031 test outside the list
of obligatory dvandvas. Compare only uniform retention or uniform loss
in each pair, making no claim about combinations of different actions.
Both groups are themselves plural. Free words are shown separately at
pause, without ca. Read the compound as masculine coordination with an
ordinary vowel junction and no special aluk. Pupil derivation is absent.
The resulting compounds for the second pair are predictions on the
given lexical analysis, without a claim of direct attestation.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.69.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.95.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.154.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
-/

inductive Pair where
  | tika | pandaraka
  deriving Repr, DecidableEq

inductive Site where
  | free | compound
  deriving Repr, DecidableEq

def Pair.entries : Pair → B031.Founder × B031.Founder
  | .tika => (.tika,.kitava)
  | .pandaraka => (.pandaraka,.andaraka)

def Pair.keys : Pair → String × String
  | .tika => ("tika","kitava")
  | .pandaraka => ("paṇḍāraka","aṇḍāraka")

def Pair.inherit? (p : Pair) (s : String) : Option String := do
  match p with
  | .tika =>
    guard ((B071.personal s .ordinary).map (·.affix) = [.«phiñ»])
    return B070.render s .phinj
  | .pandaraka =>
    guard (B068.regular s = .«iñ»)
    return B070.render s .inj

def Pair.available (p : Pair) (site : Site) : List Action :=
  let (x,y) := p.entries
  let both := site == .compound && (B031.GotraForm.pair x y).listedPair
  (B031.gotraActions x .pl both).filter (B031.gotraActions y .pl both).contains

def Pair.bases (p : Pair) (a : Action) : Option (String × String) := do
  let (x,y) := p.keys
  let u ← p.inherit? x
  let v ← p.inherit? y
  match a with
  | .keep => return (u,v)
  | .luk => return (x,y)
  | _ => none

def strip (c : Direct) (s : String) :=
  let row := if c = .nom then B031.Case.nom else .acc
  let action := B031.internal .inPratipadika (.sup row .pl)
  s ++ String.join (action.visible (B063.sup c.row .pl))

/-- The three contacts supported here are a+k, i+ā and a+a. -/
def join? (x y : String) : Option String := do
  match x.toList.reverse, y.toList with
  | 'a' :: _, 'k' :: _ => return x ++ y
  | 'i' :: xs, 'ā' :: _ =>
    let link := (B126.beforeVowel (.p .i)).map fun p => B165.letter p.radical
    return String.mk (xs.reverse ++ link) ++ y
  | 'a' :: xs, 'a' :: ys =>
    let link := B128.homogeneous [] .a .short .a .short []
    return String.mk xs.reverse ++ AngaChange.iast link ++ String.mk ys
  | _, _ => none

def project (site : Site) (c : Direct) (b : String × String) : List (List String) :=
  match site with
  | .free =>
    (directForms c .pl b.1).flatMap (fun x =>
      (directForms c .pl b.2).map fun y => [x,y])
  | .compound =>
    (join? (strip c b.1) (strip c b.2)).toList.flatMap fun s =>
      (directForms c .pl s).map fun w => [w]

def alternatives (p : Pair) (site : Site) (c : Direct) : List (Action × List String) :=
  (p.available site).flatMap fun a =>
    (p.bases a).toList.flatMap fun b => (project site c b).map (a,·)

-- connects: Panini.Batch.B071 | Panini.Derivation.AngaChange | tika_contrast | Free phiñ yields two short-i plurals, in contrast to the one short-a plural of the joined branch.
-- coverage: 2.4.68 | tika_contrast | The compound loses both phiñ affixes before taking its external plural ending. The free pair keeps both.
-- coverage: 4.1.154 | tika_contrast | The Tika and Kitava phiñ choices are realized in the free expansion, in both direct cases.
theorem tika_contrast (c : Direct) :
    alternatives .tika .free c =
      [(.keep, if c = .nom then ["taikāyanayaḥ","kaitavāyanayaḥ"]
        else ["taikāyanīn","kaitavāyanīn"])] ∧
    alternatives .tika .compound c =
      [(.luk,[if c = .nom then "tikakitavāḥ" else "tikakitavān"])] := by
  cases c <;> decide

-- connects: Panini.Batch.B031 | Panini.Batch.B126 | optional_contrast | When both iñ suffixes survive, the first short i produces a glide before the graded second member.
-- connects: Panini.Batch.B031 | Panini.Batch.B128 | optional_contrast | When both suffixes disappear the same boundary instead merges two short a vowels.
-- coverage: 2.4.69 | optional_contrast | Both uniform choices outside the obligatory list survive as distinct compounded plurals.
-- coverage: 6.1.77 | optional_contrast | The retained iñ of Paṇḍāraka supplies i before the second member's ā, giving y.
-- coverage: 6.1.101 | optional_contrast | With both iñ affixes absent the new a plus a contact gives long ā.
theorem optional_contrast (c : Direct) :
    alternatives .pandaraka .compound c =
      [(.keep,[if c = .nom then "pāṇḍārakyāṇḍārakayaḥ" else "pāṇḍārakyāṇḍārakīn"]),
       (.luk,[if c = .nom then "paṇḍārakāṇḍārakāḥ" else "paṇḍārakāṇḍārakān"])] := by
  cases c <;> decide


abbrev Reading := Pair × Site × Direct × Action

def index : List (List String × Reading) :=
  [Pair.tika,.pandaraka].flatMap fun p =>
    [Site.free,.compound].flatMap fun s =>
      [Direct.nom,.acc].flatMap fun c =>
        (alternatives p s c).map fun result => (result.2, p, s, c, result.1)

def recover (ws : List String) : Option Reading := index.lookup ws

private theorem index_spec (ws : List String) (p : Pair) (s : Site) (c : Direct) (a : Action) :
    (ws,p,s,c,a) ∈ index ↔ (a,ws) ∈ alternatives p s c := by
  simp only [index, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,h,rfl,rfl,rfl,rfl,rfl⟩
    exact h
  · intro h
    refine ⟨p, ?_, s, ?_, c, ?_, a, ws, h, rfl, rfl, rfl, rfl, rfl⟩
    · cases p <;> decide
    · cases s <;> decide
    · cases c <;> decide

theorem distinct : (index.map Prod.fst).Nodup := by decide

private theorem unique_lookup (t : List (List String × Reading))
    (h : (t.map Prod.fst).Nodup) (ws : List String) (r : Reading) :
    t.lookup ws = some r ↔ (ws,r) ∈ t := by
  induction t with
  | nil => simp
  | cons entry t ih =>
    rcases entry with ⟨w,q⟩
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases he : ws = w
    · subst w
      have hn : (ws,r) ∉ t := fun hm => h.1 (List.mem_map.mpr ⟨(ws,r),hm,rfl⟩)
      simp [hn, eq_comm]
    · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr he, he, ih h.2]

-- connects: Panini.Batch.B031 | Panini.Derivation.AngaChange | recover_iff | In the two pairs every output recovers the shared action, the lineage, the direct case and the choice of compound or free words.
theorem recover_iff (ws : List String) (p : Pair) (s : Site) (c : Direct) (a : Action) :
    recover ws = some (p,s,c,a) ↔ (a,ws) ∈ alternatives p s c := by
  rw [recover, unique_lookup index distinct, index_spec]


/-! ## Positive and negative controls -/

example : bearers .agastya 1 .nom = ["āgastyaḥ"] ∧
    bearers .agastya 2 .acc = ["āgastyau"] ∧
    bearers .agastya 4 .nom = ["agastayaḥ"] ∧
    "āgastyāḥ" ∉ bearers .agastya 4 .nom := by decide

example : bearers .kundini 1 .nom = ["kauṇḍinyaḥ"] ∧
    bearers .kundini 5 .nom = ["kuṇḍināḥ"] ∧
    "kauṇḍinyāḥ" ∉ bearers .kundini 5 .nom := by decide

example : before .agastya .pl 42114 .i = ["āgastya"] ∧
    before .agastya .pl 43081 .r = ["agasti"] ∧
    before .agastya .pl 51005 .i = ["agasti"] := by decide

example : pupils .agastya 5 .nom 3 = ["āgastīyāḥ"] ∧
    comparison .agastya 5 .nom 3 = ["āgastāḥ"] ∧
    pupils .agastya 5 .nom 1 = ["āgastīyaḥ"] ∧
    pupils .agastya 0 .nom 1 = [] := by decide

example : pupils .kundini 3 .nom 4 = ["kauṇḍināḥ"] ∧
    comparison .kundini 3 .nom 4 = ["kauṇḍināḥ"] ∧
    pupils .kundini 2 .abl 1 = ["kauṇḍināt","kauṇḍinād"] := by decide

example : recover ["taikāyanīn","kaitavāyanīn"] =
      some (.tika,.free,.acc,.keep) ∧
    recover ["tikakitavān"] = some (.tika,.compound,.acc,.luk) ∧
    recover ["taikāyanikaitavāyanīn"] = none := by decide

end Panini.Derivation.LineageLoss
