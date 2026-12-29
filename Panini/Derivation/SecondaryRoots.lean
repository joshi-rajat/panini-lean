import Panini.Batch.B026
import Panini.Batch.B031
import Panini.Batch.B032
import Panini.Batch.B033
import Panini.Batch.B035
import Panini.Batch.B063
import Panini.Batch.B123
import Panini.Batch.B153
import Panini.Batch.B166
import Panini.Batch.B167
import Panini.Batch.B170
import Panini.Batch.B175
import Panini.Batch.B179
import Panini.Batch.B180
import Panini.Batch.B181
import Panini.Batch.B192
import Panini.Batch.B200
import Panini.Grammar.Paradigm
import Panini.Grammar.Roles
import Panini.Grammar.Personal
import Panini.Grammar.VowelJunction

/-!
# A secondary root before śap or tāsi

The finite domain is kartari, third person, ordinary language, without
accent or external sandhi. We compare singular laṭ with luṭ of all three
numbers for gup 'protect', the sūtra root ṛt and kam in its own sense.
Luṭ has already been selected for a future outside the current day.
The *intended* affix class guides the earlier choice, as in the Nyāsa
on 3.1.31. We retain the actual derivational node and check whether the
tāsi operation can apply to it. The bare alternative does not inherit
a marker of an omitted affix.

The third-person luṭ endings after combination with tās are supplied
as the conventional endings tā, tārau, tāraḥ. We compute the choice of
replacement and iṭ separately. B167.tasDecision is a restricted sample
for a later thal inference. Here we apply its dentalDecision test for
ūdit directly to bare gup before t-initial tāsi. This adds gopitā to
the two illustrative forms in Kāśikā 3.1.31, as in the three forms
listed by the Laghu Siddhāntakaumudī under 7.2.44. Other inputs in the
luṭ sample take ordinary iṭ. We do not extend the ū marker to gopāya.
All base strings are SLP1 internally and the displayed forms are IAST.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.28.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.29.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.30.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.31.htm
* https://sanskritvidya.com/hi/panini/3/1/31
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.85.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.48.htm
* https://sanskritvidya.com/hi/panini/7/2/44
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.44.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/dhAtu-prakriyA/articles/dIxita-puShpA/2_ArdhadhAtuka-prakaraNa/07_luT/
-/
namespace Panini.Derivation.SecondaryRoots

open Panini.Batch Panini.Grammar

inductive Root where
  | gup | rt | kam
  deriving DecidableEq, Repr

def Root.text : Root → String
  | .gup => "gup" | .rt => "ft" | .kam => "kam"

def Root.affix : Root → B033.Extension
  | .gup => .Aya | .rt => .IyaN | .kam => .RiN

def Root.full (r : Root) := B033.extended (.verb r.text) r.affix
def Root.bare (r : Root) := B033.root r.text

inductive Tense where
  | present
  | future (n : B031.Num)
  deriving DecidableEq, Repr

def nextAffix : Tense → B063.Affix
  | .present => .otherVerbal "śap" ['ś','p']
  | .future _ => .otherVerbal "tāsi" ['i']

def following (t : Tense) : B033.Following :=
  if .ardhadhatuka ∈ B063.classes .ordinary (nextAffix t) then .ardhadhatuka else .other

def stems (r : Root) (t : Tense) : List B033.Stem :=
  B033.derive (.verb r.text) .inherent (following t)

-- coverage: 3.4.113 | classes | Ś-marked śap gives the sārvadhātuka environment.
-- coverage: 3.4.114 | classes | The verbal formative tāsi gives the contrasting ārdhadhātuka environment.
-- connects: Panini.Batch.B063 | Panini.Batch.B033 | classes | The affix classifier determines which prospective environments allow the bare alternative.
theorem classes (n : B031.Num) :
    B063.classes .ordinary (nextAffix .present) = [.sarvadhatuka] ∧
    B063.classes .ordinary (nextAffix (.future n)) = [.ardhadhatuka] ∧
    following .present = .other ∧ following (.future n) = .ardhadhatuka :=
  ⟨rfl,rfl,rfl,rfl⟩

-- coverage: 3.1.28 | branches | Gup in the sense protect selects āya.
-- coverage: 3.1.29 | branches | The lexical root ṛt selects īyaṅ.
-- coverage: 3.1.30 | branches | Kam in its own sense takes ṇiṅ.
-- coverage: 3.1.31 | branches | All three extensions are obligatory in the present sample and optional before intended tāsi.
theorem branches (r : Root) (n : B031.Num) :
    B033.select (.verb r.text) .inherent = some r.affix ∧
    stems r .present = [r.full] ∧ stems r (.future n) = [r.full,r.bare] := by
  cases r <;> exact ⟨rfl,rfl,rfl⟩

-- coverage: 3.1.32 | accepts_future | A retained secondary suffix gives a dhātu eligible for tāsi.
-- coverage: 3.1.33 | accepts_future | Both the extended and bare future branches admit tāsi exactly once in this calculation.
theorem accepts_future (r : Root) (n : B031.Num) (x : B033.Stem)
    (hx : x ∈ stems r (.future n)) :
    B033.isDhatu x = true ∧
    B033.future x .luT = some (.add x .tAsi) ∧
    B033.future (.add x .tAsi) .luT = none := by
  rw [(branches r n).2.2] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩

/-- Transcription on the closed set of sounds needed below. -/
def iastLetter : Char → String
  | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'f' => "ṛ" | 'q' => "ḍ"
  | 'R' => "ṇ" | 'S' => "ś" | 'z' => "ṣ" | 'M' => "ṃ" | 'N' => "ṅ"
  | 'Y' => "ñ" | 'C' => "ch" | 'B' => "bh" | 'D' => "dh"
  | c => String.singleton c

def iast (xs : List Char) : String := String.join (xs.map iastLetter)

def extensionGrade (a : B033.Extension) : B175.Affix :=
  match a with
  | .Aya => {kind := .ardha, first := 'A', rest := ['y','a']}
  | .IyaN => {kind := .ardha, first := 'I', rest := ['y','a'], mark := .ngit}
  | .RiN => {kind := .ardha, first := 'i', mark := .ngit}
  | .Ric => {kind := .ardha, first := 'i'}
  | .yak => {kind := .ardha, first := 'y', rest := ['a'], mark := .kit}
  | .yaN => {kind := .ardha, first := 'y', rest := ['a'], mark := .ngit}

/-- For the sampled verbal bases, ṇ triggers vṛddhi at the relevant
a-position. Its co-occurrence with ṅ blocks ordinary ik guṇa but does
not prevent that independent change of short a in kam. -/
def verbalBase (xs : List Char) (a : B033.Extension) : List Char :=
  let y := if a = .Ric ∨ a = .RiN then B170.strengthen (.ordinary .nit) xs else xs
  let aff := extensionGrade a
  B175.regular y .simple aff ++ (aff.first :: aff.rest)

def raw (r : Root) : B033.Stem → Option (List Char)
  | .bare (.verb s) => if s = r.text then some s.toList else none
  | .add (.bare (.verb s)) (.sanadi a) =>
      if s = r.text ∧ a = r.affix then some (verbalBase s.toList a) else none
  | _ => none

-- coverage: 7.2.116 | raw_eq | Ṇiṅ lengthens penultimate a of kam while the bare alternative keeps a.
-- coverage: 7.3.86 | raw_eq | The light u of gup grades before āya, but ṛt receives no parallel grade before ṅ-marked īyaṅ.
-- connects: Panini.Batch.B170 | Panini.Batch.B175 | raw_eq | The conditions on a-lengthening and ik guṇa remain independent at the two marked extensions.
theorem raw_eq (r : Root) :
    raw r r.bare = some r.text.toList ∧
    raw r r.full = some (match r with
      | .gup => "gopAya" | .rt => "ftIya" | .kam => "kAmi").toList ∧
    ((extensionGrade r.affix).ngit = true ↔ r ≠ .gup) := by
  cases r <;> decide

/-- For the three retained present extensions, īyaṅ and ṇiṅ have the
middle marker ṅ. The corresponding luṭ operation below gives the same
result from either series. -/
def series (r : Root) : B012.Pada :=
  if (extensionGrade r.affix).ngit then .atmane else .parasmai

def presentEnding (p : B012.Pada) : String :=
  (Personal.present ⟨.prathama,.eka⟩ (Personal.from12 p)).text

def ending (p : B012.Pada) (n : B031.Num) :=
  B031.lut ⟨if p = .atmane then .atmane else .parasmai, .third, n⟩

def combined : B031.LutEnding → String
  | .da => "tā" | .rau => "tārau" | .ras => "tāraḥ" | .unchanged _ => ""

-- coverage: 2.4.85 | number_only | The three luṭ substitutions are shared by both padas, in contrast to the ordinary present ending.
-- connects: Panini.Grammar.Personal | Panini.Batch.B031 | number_only | In the same third singular slot distinct present endings converge on ḍā for luṭ.
theorem number_only (p q : B012.Pada) (n m : B031.Num) :
    (presentEnding p = presentEnding q ↔ p = q) ∧
    (ending p n = ending q m ↔ n = m) ∧
    (combined (ending p n) = combined (ending q m) ↔ n = m) := by
  cases p <;> cases q <;> cases n <;> cases m <;> decide

/-- The unextended gup retains its ū marker. A secondary stem does
not qualify merely because its innermost root is gup. -/
def gupu : B167.Root := {form := ⟨[.g], .u, [.p]⟩, mark := .longU}

def augment (s : B033.Stem) : Option B167.License :=
  if s = B033.root "gup" then B167.dentalDecision gupu
  else if B166.usualIt .ardha ["t","ā","s"] = .i then some .required else some .blocked

def hasIt (s : B033.Stem) : List Bool :=
  (B167.attach (augment s) [.t]).map fun suffix => decide (suffix.head? = some .i)

-- coverage: 7.2.44 | it_choices | Bare ū-marked gup allows t or it before the future ending, independently of the choice of āya.
-- coverage: 7.2.35 | it_choices | The extended stems and remaining two bare stems take the regular iṭ before tāsi.
-- connects: Panini.Batch.B166 | Panini.Batch.B167 | it_choices | Only bare gup invokes the ūdit permission in place of invariant iṭ.
theorem it_choices (r : Root) :
    hasIt r.full = [true] ∧
    hasIt r.bare = if r = .gup then [false,true] else [true] := by
  cases r <;> decide


/-- We use the bhvādi arm of B035 only for its default śap operation,
without assigning a lexical gaṇa to the newly derived verb. -/
def signs (b : List Char) : List B035.Affix :=
  (B035.vikarana .bhvadi (iast b) none .ordinary (.sarva .kartari)).map B035.Stage.sign

def contacts (xs : List Char) (tail : String) : List String :=
  match xs.reverse, tail.toList with
  | 'e' :: front, 'a' :: rest =>
    (VowelJunction.primary .internal .e .a).map (·.surface (iast front.reverse) (String.mk rest))
  | 'e' :: front, 'i' :: rest =>
    (VowelJunction.primary .internal .e .i).map (·.surface (iast front.reverse) (String.mk rest))
  | 'a' :: front, 'a' :: rest =>
    (VowelJunction.primary .internal .a .a).map (·.surface (iast front.reverse) (String.mk rest))
  | _, _ => [iast xs ++ tail]

def lat (xs : List Char) (p : B012.Pada) : List String :=
  (signs xs).flatMap fun sign =>
    if sign = .shap then
      contacts (B175.regular xs .simple B175.sap) (B035.body sign ++ presentEnding p)
    else []

-- coverage: 6.1.78 | contacts_eq | The guṇa e of ṇi expands to ay before a of śap and i of iṭ.
-- coverage: 6.1.97 | contacts_eq | Internal a+a at the end of āya or īya and before śap retains one short a.
-- connects: Panini.Batch.B175 | Panini.Grammar.VowelJunction | contacts_eq | Open guṇa before śap feeds e+a, differing from the short-a junction on arbitrary fixed material.
theorem contacts_eq (xs : List Char) (zs : List Char) :
    contacts (B175.regular (xs ++ ['i']) .simple B175.sap) (String.mk ('a' :: zs)) =
      [iast xs ++ "aya" ++ String.mk zs] ∧
    contacts (xs ++ ['e']) (String.mk ('i' :: zs)) =
      [iast xs ++ "ayi" ++ String.mk zs] ∧
    contacts (xs ++ ['a']) (String.mk ('a' :: zs)) =
      [iast xs ++ "a" ++ String.mk zs] := by
  rw [B175.regularFinal _ _ _ _ (by decide) (by decide)]
  simp [contacts, B175.guna, VowelJunction.primary_eq, VowelJunction.target,
    VowelJunction.Result.surface]
  exact ⟨rfl,rfl,rfl⟩

/-- Distinguish iṭ from the i of the preceding secondary suffix. In the
retained ṇiṅ example we take the seṭ route, with no ṇi deletion. -/
def tasGrade (it : Bool) : B175.Affix :=
  if it then { kind := .ardha, first := 'i', rest := ['t','A','s'] }
  else { kind := .ardha, first := 't', rest := ['A','s'] }

def beforeTas (xs : List Char) (it : Bool) :=
  B175.regular (B153.loseA xs) .simple (tasGrade it)

/-- Neither pada is inferred for omitted ṇiṅ or īyaṅ. We compute
both third-person replacements and use their common result. -/
def lut (xs : List Char) (it : Bool) (n : B031.Num) : List String :=
  if ending .parasmai n = ending .atmane n then
    contacts (beforeTas xs it) ((if it then "i" else "") ++ combined (ending .parasmai n))
  else []

-- coverage: 6.4.48 | before_tas | Only the retained āya and īyaṅ stems lose their final short a before tāsi.
-- coverage: 7.3.84 | before_tas | The retained ṇiṅ has i at the end of the stem, giving e before the iṭ-augmented affix.
-- connects: Panini.Batch.B153 | Panini.Batch.B175 | before_tas | Final-a loss precedes the grade check, which separately distinguishes bare ṛt from the extended stem.
theorem before_tas :
    beforeTas "gopAya".toList true = "gopAy".toList ∧
    beforeTas "gup".toList true = "gop".toList ∧
    beforeTas "gup".toList false = "gop".toList ∧
    beforeTas "ftIya".toList true = "ftIy".toList ∧
    beforeTas "ft".toList true = "art".toList ∧
    beforeTas "kAmi".toList true = "kAme".toList ∧
    beforeTas "kam".toList true = "kam".toList := by decide

structure Trace where
  stem : B033.Stem
  outer : B033.Stem
  it : Bool
  surface : String
  deriving DecidableEq, Repr

def realize (r : Root) (t : Tense) (s : B033.Stem) : List Trace :=
  (raw r s).toList.flatMap fun b =>
    match t with
    | .present =>
      if B033.isDhatu s then (lat b (series r)).map (fun w => ⟨s,s,false,w⟩) else []
    | .future n =>
      (B033.future s .luT).toList.flatMap fun outer =>
        (hasIt s).flatMap fun it => (lut b it n).map fun w => ⟨s,outer,it,w⟩

def derive (r : Root) (t : Tense) : List Trace :=
  (stems r t).flatMap (realize r t)

def words (r : Root) (t : Tense) : List String := (derive r t).map Trace.surface

theorem source {r : Root} {t : Tense} {x : Trace} (h : x ∈ derive r t) :
    x.stem ∈ stems r t ∧
    match t with
    | .present => x.outer = x.stem ∧ x.it = false
    | .future _ => B033.future x.stem .luT = some x.outer ∧ x.it ∈ hasIt x.stem := by
  obtain ⟨s,hs,hx⟩ := List.mem_flatMap.mp h
  obtain ⟨b,_,hx⟩ := List.mem_flatMap.mp hx
  cases t with
  | present =>
    simp only at hx
    split at hx
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      exact ⟨hs,rfl,rfl⟩
    · contradiction
  | future n =>
    obtain ⟨o,ho,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨it,hi,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨hs,by simpa using ho,hi⟩

-- coverage: 3.1.68 | presents | The default agent sign śap applies to all three secondary roots, with present endings selected by the two marked histories.
-- connects: Panini.Batch.B033 | Panini.Grammar.Personal | presents | The mandatory extensions determine different series in the present third singular.
theorem presents :
    words .gup .present = ["gopāyati"] ∧ words .rt .present = ["ṛtīyate"] ∧
    words .kam .present = ["kāmayate"] := by decide

def futureHeads : Root → List String
  | .gup => ["gopāyi","gop","gopi"]
  | .rt => ["ṛtīyi","arti"]
  | .kam => ["kāmayi","kami"]

-- connects: Panini.Batch.B033 | Panini.Batch.B167 | futures | The lexical optional stem and the independent ūdit option produce three gup outputs but only two for ṛt or kam at each number.
theorem futures (r : Root) (n : B031.Num) :
    words r (.future n) = (futureHeads r).map (· ++ combined (ending .parasmai n)) := by
  cases r <;> cases n <;> decide

theorem spelling_examples :
    words .gup (.future .sg) = ["gopāyitā","goptā","gopitā"] ∧
    words .rt (.future .sg) = ["ṛtīyitā","artitā"] ∧
    words .kam (.future .sg) = ["kāmayitā","kamitā"] := by decide


def histories (r : Root) (t : Tense) : List (B033.Stem × Bool) :=
  (stems r t).flatMap fun s =>
    (if t = .present then [false] else hasIt s).map (s, ·)

/-- A surface by itself suffices to recover the actual licensed
extension and the iṭ decision, given this root and finite cell. -/
def readings (r : Root) (t : Tense) (word : String) : List (B033.Stem × Bool) :=
  ((derive r t).filter (·.surface == word)).map fun x => (x.stem,x.it)

theorem faithful (r : Root) (t : Tense) :
    (derive r t).map (fun x => (x.stem,x.it)) = histories r t ∧
    (words r t).Nodup := by
  cases t with
  | present => cases r <;> decide
  | future n => cases r <;> cases n <;> decide

private theorem only_one (xs : List Trace) (x : Trace) (h : x ∈ xs)
    (nd : (xs.map Trace.surface).Nodup) :
    xs.filter (·.surface == x.surface) = [x] := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp h with h|h
    · subst y
      rw [List.filter_cons_of_pos (by simp)]
      have absent : ys.filter (·.surface == x.surface) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro z hz
        obtain ⟨hmem,eq⟩ := List.mem_filter.mp hz
        exact nd.1 (List.mem_map.mpr ⟨z,hmem,beq_iff_eq.mp eq⟩)
      rw [absent]
    · have neq : y.surface ≠ x.surface := fun e =>
        nd.1 (List.mem_map.mpr ⟨x,h,e.symm⟩)
      rw [List.filter_cons_of_neg (by simpa using neq)]
      exact ih h nd.2

theorem invert {r : Root} {t : Tense} {x : Trace} (h : x ∈ derive r t) :
    readings r t x.surface = [(x.stem,x.it)] := by
  unfold readings
  rw [only_one _ x h (faithful r t).2]
  rfl

theorem ambiguity (r : Root) (t : Tense) :
    (∃ u v, u ∈ derive r t ∧ v ∈ derive r t ∧
      u.stem = v.stem ∧ u.it ≠ v.it) ↔ r = .gup ∧ t ≠ .present := by
  have eq : (∃ u v, u ∈ derive r t ∧ v ∈ derive r t ∧
      u.stem = v.stem ∧ u.it ≠ v.it) ↔
      ∃ s, (s,true) ∈ histories r t ∧ (s,false) ∈ histories r t := by
    rw [← (faithful r t).1]
    simp only [List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨u,v,hu,hv,he,hne⟩
      cases hi : u.it <;> cases hj : v.it <;> simp [hi,hj] at hne
      · exact ⟨u.stem, ⟨v,hv,he.symm,hj⟩, ⟨u,hu,rfl,hi⟩⟩
      · exact ⟨u.stem, ⟨u,hu,rfl,hi⟩, ⟨v,hv,he.symm,hj⟩⟩
    · rintro ⟨s,⟨u,hu,eu,hi⟩,⟨v,hv,ev,hj⟩⟩
      exact ⟨u,v,hu,hv,eu.trans ev.symm,by simp [hi,hj]⟩
  rw [eq]
  cases t with
  | present => simp [histories, (branches r .sg).2.1]
  | future n =>
    simp only [histories, (branches r n).2.2, List.flatMap_cons,List.flatMap_nil,
      (it_choices r).1, (it_choices r).2]
    cases r <;> simp

/-! ## Other paths through ṇic and yak

For nominal ṇic use only the six bases in B032, retaining the
alternative of no synthetic verb as a distinct proposal. We display
the making forms without preverbs, and supply saṃ- for vastra in
covering. In the 3.1.25 sample satya has its traditional āpuk
treatment, supplied as a lexical stem edit. For the nominal bases
we keep the stem edit separate from the verbal grade calculation.
In the verbal ṇic example take transitive pac with an original object.
The previous argument identities remain available to the pada rule. No sense inference from the word is attempted.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.21.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.25.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.26.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.27.htm
-/

inductive Noun where
  | munda | misra | slaksna | lavana | vrata | vastra
  deriving DecidableEq, Repr

def Noun.slp : Noun → String
  | .munda => "muRqa" | .misra => "miSra" | .slaksna => "SlakzRa"
  | .lavana => "lavaRa" | .vrata => "vrata" | .vastra => "vastra"

def Noun.text (n : Noun) := iast n.slp.toList

/-- Render only an accepted secondary construction. We supply the
parasmaipada reading for the nominal sample. -/
def synthetic (p : B012.Pada) (s : B033.Stem) : List String :=
  if B033.isDhatu s then
    match s with
    | .add (.bare (.noun b)) (.sanadi .Ric) =>
      let x := if b = "satya" then "satyAp".toList else B153.loseA b.toList
      (lat (x ++ ['i']) p).map (fun w => if b = "vastra" then "saṃ" ++ w else w)
    | .add (.bare (.verb b)) (.sanadi a) =>
      if b ∈ ["cur","cint","pac"] ∧ a = .Ric ∨ b = "kaRqU" ∧ a = .yak ∨
        b ∈ ["paR","pan"] ∧ a = .Aya
      then lat (verbalBase b.toList a) p else []
    | _ => []
  else []

def denom (n : Noun) (r : B032.Role) (a : B032.Action) : List (Option String) :=
  (B032.denom n.text r a).flatMap fun
    | none => [none]
    | some .nic => (synthetic .parasmai (B033.extended (.noun n.slp) .Ric)).map some
    | _ => []

theorem noun_stem (n : Noun) :
    synthetic .parasmai (B033.extended (.noun n.slp) .Ric) =
      [(if n = .vastra then "saṃ" else "") ++ n.text ++ "yati"] := by
  cases n <;> decide

-- coverage: 3.1.21 | nominal | Six object bases yield a synthetic ṇic word only in their licensed action, preserving the analytic option.
-- connects: Panini.Batch.B032 | Panini.Batch.B033 | nominal | Selection of ṇic from the lexical action grants dhātu status to the nominal base before generating the word.
theorem nominal (n : Noun) (r : B032.Role) (a : B032.Action) (w : String) :
    some w ∈ denom n r a ↔
      (r = .object ∧
        ((a = .make ∧ n ∈ [.munda,.misra,.slaksna,.lavana]) ∨
          ((a = .eat ∨ a = .abstain) ∧ n = .vrata) ∨ (a = .cover ∧ n = .vastra))) ∧
      w = (if n = .vastra then "saṃ" else "") ++ n.text ++ "yati" := by
  have link : some w ∈ denom n r a ↔ some B032.Affix.nic ∈ B032.denom n.text r a ∧
      w = (if n = .vastra then "saṃ" else "") ++ n.text ++ "yati" := by
    rw [denom,List.mem_flatMap]
    constructor
    · rintro ⟨_|f,h,hw⟩
      · contradiction
      cases f <;> simp [noun_stem] at hw
      exact ⟨h,hw⟩
    · rintro ⟨h,rfl⟩
      exact ⟨some .nic,h,by simp [noun_stem]⟩
  rw [link,B032.denominative_nic]
  cases n <;> simp +decide

theorem analytic (n : Noun) (r : B032.Role) (a : B032.Action) : none ∈ denom n r a := by
  apply List.mem_flatMap.mpr
  refine ⟨none,?_,by simp⟩
  rcases B032.denom_options n.text r a with h|⟨f,h⟩ <;> simp [h]


def latFrom (base : B033.Base) (m : B033.Meaning) (p : B012.Pada) : List String :=
  (B033.derive base m (following .present)).flatMap (synthetic p)

-- coverage: 3.1.25 | nic_lexical | Two nominal senses with lexical āpuk on satya and two curādi verbs in their own senses reach ṇic and śap.
-- connects: Panini.Batch.B033 | Panini.Batch.B175 | nic_lexical | Guṇa in cur and the unchanged cluster in cint are tested on selected, noncausative ṇic derivations.
theorem nic_lexical :
    latFrom (.noun "rUpa") .show .parasmai = ["rūpayati"] ∧
    latFrom (.noun "satya") .tellTruth .parasmai = ["satyāpayati"] ∧
    latFrom (.noun "satya") .show .parasmai = [] ∧
    latFrom (.verb "cur") .inherent .parasmai = ["corayati"] ∧
    latFrom (.verb "cint") .inherent .parasmai = ["cintayati"] := by decide

def cause (x y : B012.Participant) (f : B012.Fruit) : List String :=
  (B012.select .agent (.nic .pac .bare ⟨x,some y,false⟩) f).flatMap
    (latFrom (.verb "pac") .cause ·)

-- coverage: 3.1.26 | cause_forms | The transitive causative of pac takes ṇic and lengthens the penultimate vowel before present realization.
-- coverage: 1.3.74 | cause_forms | The causer's benefit controls the series for this original transitive input.
-- connects: Panini.Batch.B012 | Panini.Batch.B033 | cause_forms | Ṇic as the causative operator and the object in the prior frame jointly supply present words from the benefit reading.
theorem cause_forms (x y : B012.Participant) (f : B012.Fruit) :
    cause x y f = match f with
      | .other => ["pācayati"] | .agent => ["pācayate"] | .byWord => ["pācayati","pācayate"] := by
  unfold cause
  change (B012.choices _ f).flatMap _ = _
  rw [(B012.ordinaryNic x y f).2]
  cases f <;> decide

/-- Kaṇḍūñ has the ñ marker of the root. Its yak both creates a
secondary verb and blocks the potential guṇa of final ū. -/
def itch (b : B033.Base) (f : B012.Fruit) : List String :=
  (B012.realize .fruitDependent f).flatMap (latFrom b .inherent ·)

-- coverage: 3.1.27 | verbal_yak | Only the verbal homonym of kaṇḍū receives yak, with both attested present series under their respective readings.
-- coverage: 1.3.72 | verbal_yak | The lexical ñ of kaṇḍūñ directs the agent-benefiting result to the middle series.
-- connects: Panini.Batch.B033 | Panini.Batch.B175 | verbal_yak | The k marker of yak blocks ū to o on the actual verbal input.
theorem verbal_yak (f : B012.Fruit) :
    itch (.noun "kaRqU") f = [] ∧
    itch (.verb "kaRqU") f = (B012.byFruit f).map (fun p => "kaṇḍūya" ++ presentEnding p) ∧
    B175.regular "kaRqU".toList .simple (extensionGrade .yak) = "kaRqU".toList ∧
    B175.regular "kaRqU".toList .simple {extensionGrade .yak with mark := .free} =
      "kaRqo".toList := by
  cases f <;> decide

/-!
The two readings of paṇ in Kāśikā 3.1.28 and 2.3.57 share a root
but differ both in stem selection and in the availability of the
specific relational object. The bare root in trade is a lexical
present. It is independent of the 3.1.31 omission. As in B026,
the relational branch asks only about the particular genitive.
The object is unexpressed. The forms are independent citations.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.57.htm
-/
inductive PanSense where
  | praise | trade
  deriving DecidableEq, Repr

def PanSense.extension : PanSense → B033.Meaning
  | .praise => .praise | .trade => .trade

def PanSense.verb : PanSense → B026.Verb
  | .praise => ⟨.pan,.praise,[],.entity⟩
  | .trade => ⟨.pan,.trade,[],.entity⟩

def panWords (s : PanSense) : List String :=
  let b := B033.Base.verb "paR"
  match B033.select b s.extension with
  | none => if s = .trade then lat "paR".toList .atmane else []
  | some _ => latFrom b s.extension .parasmai

def panClause (s : PanSense) (m : B026.Construal) (b : String)
    (g : Paradigm.Gender) (n : B063.Count) : List (String × String) :=
  (B026.governed s.verb .object m).flatMap fun c =>
    (Paradigm.forms b g (Roles.nominalRow c) n).flatMap fun w =>
      (panWords s).map (w, ·)

-- coverage: 3.1.28 | praise_trade | Paṇ in praise takes āya and the active series, whereas the trading root is bare with a middle ending.
-- coverage: 2.3.57 | praise_trade | In this two-sense sample only trade allows the specific relational genitive. Direct objects take the accusative.
-- connects: Panini.Batch.B026 | Panini.Batch.B033 | praise_trade | The same lexical sense controls both the special complement and the occurrence of āya.
theorem praise_trade (s : PanSense) (b : String) (g : Paradigm.Gender) (n : B063.Count) :
    panClause s .direct b g n =
      (Paradigm.forms b g .acc n).map (·, if s = .praise then "paṇāyati" else "paṇate") ∧
    panClause s .relational b g n =
      if s = .trade then (Paradigm.forms b g .gen n).map (·, "paṇate") else [] := by
  have forms : panWords .praise = ["paṇāyati"] ∧ panWords .trade = ["paṇate"] := by decide
  cases s <;> simp [panClause, PanSense.verb, B026.governed, B026.specificRelation,
    B026.ordinary, B026.transactional, Roles.nominalRow, forms.1, forms.2, List.map_eq_flatMap]

theorem choices_contrast :
    denom .munda .object .make = [none,some "muṇḍayati"] ∧
    denom .vastra .object .cover = [none,some "saṃvastrayati"] ∧
    denom .vrata .object .eat = denom .vrata .object .abstain ∧
    denom .vrata .object .eat = [none,some "vratayati"] ∧
    denom .vrata .agent .eat = [none] ∧
    itch (.verb "kaRqU") .agent = ["kaṇḍūyate"] ∧
    itch (.verb "kaRqU") .other = ["kaṇḍūyati"] ∧
    panClause .praise .direct "brāhmaṇ" .masc .pl = [("brāhmaṇān","paṇāyati")] ∧
    panClause .trade .relational "dhan" .neuter .sg = [("dhanasya","paṇate")] := by decide


/-! ## Overt yaṅ and the internal nasal

Here we take the one-vowel pac, kram, jap and car. The reduced copy,
the stem and the augment are kept separate until we can test the
following consonant. The stop onsets permit the ordinary internal
anusvāra analysis of n. No inference about vowel or glide onsets,
elided yaṅ, perfects, or exceptional intensive licenses is intended.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.22.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.85.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.58.htm
-/

inductive Intensive where
  | pac | kram | jap | car
  deriving DecidableEq, Repr

def block : Intensive → B123.Block
  | .pac => ⟨[.p],.a,[.c]⟩
  | .kram => ⟨[.k,.r],.a,[.m]⟩
  | .jap => ⟨[.j],.a,[.p]⟩
  | .car => ⟨[.c],.a,[.r]⟩

def consonant : B123.C → Option Sound
  | .p => some .p | .c => some .c | .k => some .k | .r => some .r
  | .m => some .m | .j => some .j | _ => none

def parseBlock (b : B123.Block) : Option B179.Copy := do
  if b.vowel ≠ .a then none else
    return ⟨← b.onset.mapM consonant,.a,← b.coda.mapM consonant⟩

def asBase (b : B179.Copy) : B181.Base :=
  ⟨b.onset.map (iastLetter ∘ B175.code), .a, b.coda.map (iastLetter ∘ B175.code)⟩

def stop : Sound → Option B192.Phone
  | .p => some (.stop .labial .tenuis) | .c => some (.stop .palatal .tenuis)
  | .k => some (.stop .velar .tenuis) | .j => some (.stop .palatal .voiced)
  | _ => none

def nasal (next : Sound) : List Char :=
  (stop next).toList.flatMap fun phon =>
  (B192.nasals .internal [] .dental phon []).flatMap fun result =>
  if result ≠ .anusvara then [] else
    (B200.parasavarna .anusvara next false).filterMap fun
      | .bare x => some (B175.code x)
      | _ => none

-- coverage: 8.3.24 | assimilation | The internal n following the copy goes to anusvāra before each of the sampled stops.
-- coverage: 8.4.58 | assimilation | That anusvāra gives ṅ before k but ñ before j and c.
-- connects: Panini.Batch.B192 | Panini.Batch.B200 | assimilation | The internal nasal output is passed to the homorganic substitution for the very same trigger.
theorem assimilation :
    nasal .k = ['N'] ∧ nasal .j = ['Y'] ∧ nasal .c = ['Y'] := by decide

def copies (d : B123.Copies) : List (List Char) :=
  (parseBlock d.first).toList.flatMap fun x =>
  (parseBlock d.second).toList.flatMap fun y =>
  let z := B179.reduceCopy .other true x
  let onset := String.mk (z.onset.map B175.code)
  y.onset.head?.toList.flatMap fun next =>
  let base := asBase y
  (B181.additions .yang ⟨onset,.a⟩ base).flatMap fun aug =>
  let adds : List B180.Addition := match aug with
    | "" => [.none]
    | "n" => [.nuk]
    | _ => []
  adds.flatMap fun add =>
  let piece := B180.intensiveCopy .yang add ⟨onset,.a⟩
  let links := if add = .nuk then (nasal next).map (fun c => [c]) else [[]]
  let slp := piece.text.toList.map fun c => if c = 'ā' then 'A' else c
  links.map fun link => slp ++ link ++ (B181.innerU base).text.toList ++ ['y','a']

def reduplicate (r : Intensive) : List (List Char) :=
  match B123.advance .yang (.root 0 (.one (block r))) with
  | .copied d => copies d
  | _ => []

def intensive (r : Intensive) (m : B033.Meaning) : List String :=
  (parseBlock (block r)).toList.flatMap fun b =>
  let verb := B033.Base.verb (asBase b).text
  (B033.derive verb m (following .present)).flatMap fun s =>
  if s = B033.extended verb .yaN then
    (reduplicate r).flatMap (lat · .atmane)
  else []

-- coverage: 6.1.9 | copies_eq | Yaṅ doubling supplies both blocks for the reduplicating and base operations.
-- coverage: 7.4.83 | copies_eq | Short a lengthens only on the pac copy lacking the k-marked augment.
-- coverage: 7.4.85 | copies_eq | Nasal-final kram supplies n after the copy.
-- coverage: 7.4.86 | copies_eq | Jap also supplies n although its final is oral.
-- coverage: 7.4.87 | copies_eq | The car copy receives n.
-- coverage: 7.4.88 | copies_eq | Only the second member car takes u.
-- connects: Panini.Batch.B123 | Panini.Batch.B179 | copies_eq | Actual duplicated blocks from the one-vowel roots feed reduction and the k to c change.
-- connects: Panini.Batch.B181 | Panini.Batch.B200 | copies_eq | The independent sources of n trigger distinct phonetic realizations before the following root.
theorem copies_eq :
    reduplicate .pac = ["pApacya".toList] ∧
    reduplicate .kram = ["caNkramya".toList] ∧
    reduplicate .jap = ["jaYjapya".toList] ∧
    reduplicate .car = ["caYcurya".toList] := by decide

def intensiveWord : Intensive → String
  | .pac => "pāpacyate" | .kram => "caṅkramyate"
  | .jap => "jañjapyate" | .car => "cañcuryate"

def fits : Intensive → B033.Meaning → Bool
  | .pac, .repeated | .pac, .intense | .kram, .crooked
  | .jap, .blameAction | .car, .blameAction => true
  | _, _ => false

-- coverage: 3.1.22 | intensive_eq | Pac takes yaṅ with repeated and intensive readings.
-- coverage: 3.1.23 | intensive_eq | Kram requires crooked motion. Ordinary repetition fails.
-- coverage: 3.1.24 | intensive_eq | Jap and car require censure of the action. Censure of an agent fails.
-- connects: Panini.Batch.B033 | Panini.Batch.B181 | intensive_eq | Semantic eligibility gates the same stem's copy augment and the change of car to cur before inflection.
theorem intensive_eq (r : Intensive) (m : B033.Meaning) :
    intensive r m = if fits r m then [intensiveWord r] else [] := by
  cases r <;> cases m <;> decide

end Panini.Derivation.SecondaryRoots
