import Panini.RuleExact

/-!
# The nineteen Vedic citations in 7.2.34

We take the first analysis of the final group in the Kāśikā, namely
substitution for śap rather than its deletion and a new iṭ. Nyāsa
[on this rule](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.34.htm)
specifies the lexical roots and the force of iti and ca. The latter
carries Vedic restriction into this list alone, stopping before 35.

The operation realizes the boundary from the root to the end of
the indicated formation, not case inflection. The left side is the
current prefix plus adjusted root up to that boundary, in IAST.
Nasal loss in skabh and stabh and the consonant contacts of uttabh
and ujjval are supplied by their own operations. The root and
immediately governing prefix are independently analysed. Except for
stambh, an unqualified citation does not exclude preverbs. Compare
viṣkabhita, praśāstṛ and abhyamiti. By the explicit separate citation
of uttabhita only bare or ud-prefixed stambh qualifies.

The niṣṭhā citations are the listed participles in kta. Vikastā
has collective inflection, not a restriction to plural or feminine.
In the tṛc group varūtrī is the express feminine illustration of
the long member. Its quoted jas realization varūtrīḥ is explicitly
non-binding, so that the same stem also underlies varūtrayaḥ.
No independent extension of this specific feminine citation to other
stems is asserted. Their ordinary feminine formation is unaffected.
-/
namespace Panini.Certified.VedicInsertions
abbrev Text := List Char

inductive Root where
  | grasEat | skambh | stambh | catAsk | kasMove
  | shasHarm | shamsPraise | shaasTeach | cross | vrNg | vrNy
  | jvalShine | ksar | ksam | vam | amMove | other
  deriving DecidableEq

inductive Pre where
  | bare | ud | vi | abhi | other
  deriving DecidableEq

inductive Formation where
  | kta | trc | trcNgip | shapTip | other
  deriving DecidableEq

/-- Independent corpus records for the rare long ī of the final group.
The regular short substitute does not need a record. -/
structure Report where
  verb : Root
  pre : Pre
  spelling : Text

structure Site where
  vedic : Bool
  root : Root
  pre : Pre
  form : Formation
  base : Text
  reported : List Report
  out : Text

def quoted : Report := ⟨.amMove,.abhi,"abhyamīti".toList⟩

def rare (x : Site) :=
  (quoted :: x.reported).any fun r =>
    r.verb == x.root && r.pre == x.pre && r.spelling == x.base ++ "īti".toList

def tails (x : Site) : List Text :=
  let v := x.root
  let p := x.pre
  match x.form with
  | .kta =>
    (if [Root.grasEat,.skambh].contains v ||
        (v == .stambh && [Pre.bare,.ud].contains p) then [['i','t','a']] else []) ++
    (if v == .catAsk || (v == .kasMove && p == .vi) then [['t','a']] else [])
  | .trc =>
    (if (v == .shasHarm && p == .vi) || [Root.shamsPraise,.shaasTeach].contains v
        then [['t','ṛ']] else []) ++
    (if [Root.cross,.vrNg,.vrNy].contains v
        then ['u','ū'].map (fun a => a :: ['t','ṛ']) else [])
  | .trcNgip =>
    if [Root.vrNg,.vrNy].contains v then [['ū','t','r','ī']] else []
  | .shapTip =>
    if (v == .jvalShine && p == .ud) || [Root.ksar,.ksam,.vam,.amMove].contains v
      then ['i','t','i'] :: (if rare x then [['ī','t','i']] else []) else []
  | .other => []

def insert (x : Site) :=
  x.vedic && (tails x).any fun z => x.out == x.base ++ z


/-- Declarative outcome relation grouped by the grammatical operation. -/
def Insert (x : Site) :=
  x.vedic = true ∧
    match x.form with
    | .kta =>
      (((x.root = .grasEat ∨ x.root = .skambh) ∨
         (x.root = .stambh ∧ (x.pre = .bare ∨ x.pre = .ud))) ∧
        x.out = x.base ++ "ita".toList) ∨
      ((x.root = .catAsk ∨ (x.root = .kasMove ∧ x.pre = .vi)) ∧
        x.out = x.base ++ "ta".toList)
    | .trc =>
      (((x.root = .shasHarm ∧ x.pre = .vi) ∨ x.root = .shamsPraise ∨ x.root = .shaasTeach) ∧
        x.out = x.base ++ "tṛ".toList) ∨
      ((x.root = .cross ∨ x.root = .vrNg ∨ x.root = .vrNy) ∧
        (x.out = x.base ++ "utṛ".toList ∨ x.out = x.base ++ "ūtṛ".toList))
    | .trcNgip =>
      (x.root = .vrNg ∨ x.root = .vrNy) ∧ x.out = x.base ++ "ūtrī".toList
    | .shapTip =>
      ((x.root = .jvalShine ∧ x.pre = .ud) ∨ x.root = .ksar ∨ x.root = .ksam ∨
       x.root = .vam ∨ x.root = .amMove) ∧
        (x.out = x.base ++ "iti".toList ∨
          ((∃ r ∈ quoted :: x.reported, r.verb = x.root ∧ r.pre = x.pre ∧
             r.spelling = x.base ++ "īti".toList) ∧ x.out = x.base ++ "īti".toList))
    | .other => False

private theorem realize (x : Site) (zs : List Text) :
    zs.any (fun z => x.out == x.base ++ z) = true ↔
      x.out ∈ zs.map (fun z => x.base ++ z) := by
  simp only [List.any_eq_true, beq_iff_eq, List.mem_map]
  constructor <;> rintro ⟨z,h,e⟩ <;> exact ⟨z,h,e.symm⟩

private def participle : Site :=
  ⟨true,.stambh,.ud,.kta,"uttabh".toList,[],"uttabhita".toList⟩

-- coverage: 7.2.34 | exactVedic | Realize all nineteen Vedic citations with the kta insertions and omissions, tṛc zero and u or ū choices, explicit varūtrī and five śap substitutions including cited long ī.
-- reading: 7.2.34 | exactVedic | Kāśikā's first tip analysis, Nyāsa on prefix restrictions and illustrative inflection of vikasta and varūtrī. The list is Vedic only | Identified root, governing prefix, formation, prefix and adjusted root sounds, citations for rare ī, proposed complete form before nominal inflection | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactVedic : RuleExact "7.2.34" insert Insert := by
  refine ⟨?_,⟨participle,by decide⟩,⟨{participle with pre := .vi},by decide⟩⟩
  intro x
  simp only [insert,Bool.and_eq_true,realize]
  have reverseEq (z : Text) : x.base ++ z = x.out ↔ x.out = x.base ++ z := eq_comm
  cases h : x.form <;>
    simp [tails,Insert,h,reverseEq,List.mem_ite_nil_right,String.toList,rare,
      List.any_eq_true,and_assoc]

end Panini.Certified.VedicInsertions
