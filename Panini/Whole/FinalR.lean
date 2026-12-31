import Panini.Whole.Pass
import Panini.Certified.EndingUsage
import Panini.Certified.FinalConsonants
import Panini.Certified.ConsonantChoice
import Panini.Certified.ClusterChanges

/-!
# Root-final ṝ into the two niṣṭhā endings

A local derivation of participial stems in ordinary speech. The four root
entries are stṝ (cover), śṝ (break), ṝ (motion) and pṝ (pālana/pūraṇa).
The last entry is specifically the pṝ of the prohibition at 8.2.57.
The input supplies the final live vowel, competing grade, affix identity
after marker processing and intervening material after decisions such as
iṭ. A missing contact rejects this route. Both members are in one pada
in saṃhitā. Any already resolved left context is kept outside the root,
even a preverb ending in m. Spellings are SLP1 with no accent.

The Kāśikā and Nyāsa give āstīrṇam and viśīrṇam, distinguish sam + ṝ
from a labial within the root, and explain the retained t of pūrta.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.100.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.102.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.42.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.57.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.77.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.1.htm

The result stops before case inflection. No claim about preverb licensing,
external sandhi, other lexical exceptions, the vocative augment (7.1.99),
penultimate ṝ (7.1.101) or Vedic variation (7.1.103).
-/

namespace Panini.Whole.FinalR
open Certified Batch
open B187 (Ending)
abbrev Text := List Char

inductive Root where
  | spread | shatter | move | protect
  deriving DecidableEq

def Root.onset : Root → Text
  | .spread => ['s','t']
  | .shatter => ['S']
  | .move => []
  | .protect => ['p']

def Root.key (r : Root) := String.mk (r.onset ++ ['F'])

structure Input where
  root : Root
  left : Text := []
  focus : Char := 'F'
  grade : Option EndingChanges.Grade := none
  ending : Ending := .kta
  gap : Text := []

def Clear (x : Input) := x.focus = 'F' ∧ x.grade = none
def Direct (x : Input) := x.gap = [] ∧ (x.ending = .kta ∨ x.ending = .ktavatu)
def Eligible (x : Input) := Clear x ∧ Direct x

instance (x : Input) : Decidable (Clear x) := by unfold Clear; infer_instance
instance (x : Input) : Decidable (Direct x) := by unfold Direct; infer_instance
instance (x : Input) : Decidable (Eligible x) := by unfold Eligible; infer_instance

/-! Only the inside of the root is submitted for replacement. The root
spelling is passed on as a whole, so its last sound must be recovered at
the next step. -/

def site (x : Input) (w : Text) : EndingChanges.Liquid :=
  {kind := .root, before := x.root.onset, focus := x.focus, grade := x.grade, result := w}

def replace (x : Input) : Option Text :=
  let lab := EndingChanges.rounded (site x [])
  let q := site x (x.root.onset ++ [if lab then 'u' else 'i','r'])
  if EndingChanges.liquidRun lab q then some q.result else none

def short (r : Root) := if r = .protect then 'u' else 'i'
def radical (r : Root) := r.onset ++ [short r,'r']

theorem lip (x : Input) (w : Text) :
    EndingChanges.rounded (site x w) = true ↔ x.root = .protect := by
  change x.root.onset.reverse.head?.any B164.labial = true ↔ x.root = .protect
  cases x.root <;> decide

theorem replacement (x : Input) :
    replace x = if Clear x then some (radical x.root) else none := by
  have lab (w : Text) : EndingChanges.Labial (site x w) ↔ x.root = .protect :=
    (EndingUsage.rounded_iff _).symm.trans (lip x w)
  have rr (w : Text) : EndingChanges.RootR (site x w) ↔ Clear x := by
    cases h : x.grade <;> simp [EndingChanges.RootR,site,Clear,h]
  by_cases p : x.root = .protect
  · have u := (lip x []).mpr p
    unfold replace
    simp only [u,if_true,EndingChanges.exactUr.iff_spec,EndingChanges.Ur,rr,lab]
    simp [site,p,radical,short]
  · have i := Bool.eq_false_iff.mpr (mt (lip x []).mp p)
    unfold replace
    simp only [i,Bool.false_eq_true,if_false,EndingChanges.exactIr.iff_spec,
      EndingChanges.Ir,rr,lab]
    simp [site,p,radical,short]

/-! The general proposal changes t to n. A successful prohibition on
the same site replaces that proposal with the retained t. Both tests see
the actual suffix and gap, including an inserted i if supplied. -/

def frame (x : Input) (w : Text) : FinalConsonants.Frame :=
  {key := x.root.key, lead := w.dropLast, last := w.getLast?.getD ' ',
   ending := x.ending, intervening := x.gap}

def suffix : Ending → B188.Nistha
  | .ktavatu => .ktavatu
  | _ => .kta

def proposal (s : FinalConsonants.Frame) (h : Char) :=
  FinalConsonants.realize s (suffix s.ending) h

def nasal (s : FinalConsonants.Frame) :=
  FinalConsonants.test (FinalConsonants.operations .contact) ⟨s,proposal s 'n'⟩

def prohibition (s : FinalConsonants.Frame) :=
  FinalConsonants.test (FinalConsonants.operations .block) ⟨s,proposal s 't'⟩

def join (x : Input) (w : Text) : Option Text :=
  let s := frame x w
  if nasal s then some (proposal s (if prohibition s then 't' else 'n')) else none

def exposed (x : Input) (v : Char) : FinalConsonants.Frame :=
  {key := x.root.key, lead := x.root.onset ++ [v], last := 'r',
   ending := x.ending, intervening := x.gap}

theorem expose (x : Input) (v : Char) :
    frame x (x.root.onset ++ [v,'r']) = exposed x v := by
  unfold frame exposed
  cases x.root <;> rfl

theorem nasal_iff (x : Input) (v : Char) : nasal (exposed x v) = true ↔ Direct x := by
  rw [nasal,FinalConsonants.exactContact.iff_spec]
  cases e : x.ending <;>
    simp [FinalConsonants.prescription,FinalConsonants.authorized,
      FinalConsonants.contactForm,exposed,proposal,FinalConsonants.realize,
      B188.Nistha.tail,suffix,Direct,e]

theorem prohibition_iff (x : Input) (v : Char) :
    prohibition (exposed x v) = true ↔ Direct x ∧ x.root = .protect := by
  rw [prohibition,FinalConsonants.exactProhibition.iff_spec]
  have key : (x.root.key = "DyA" ∨ x.root.key = "KyA" ∨ x.root.key = "pF" ∨
      x.root.key = "mUrC" ∨ x.root.key = "mad") ↔ x.root = .protect := by
    cases x.root <;> decide
  cases e : x.ending <;>
    simp [FinalConsonants.prescription,FinalConsonants.authorized,
      FinalConsonants.contactForm,exposed,proposal,FinalConsonants.realize,
      B188.Nistha.tail,suffix,Direct,e,key]

def tail : Ending → Text
  | .ktavatu => ['a','v','a','t']
  | _ => ['a']

def initial (r : Root) := if r = .protect then 't' else 'n'
def line (r : Root) (v c : Char) (rest : Text) := r.onset ++ v :: 'r' :: c :: rest

theorem proposed (x : Input) (v c : Char) :
    proposal (exposed x v) c = line x.root v c (tail x.ending) := by
  simp [proposal,exposed,FinalConsonants.realize,line]
  cases x.ending <;> rfl

-- connects: Panini.Certified.EndingChanges | Panini.Certified.FinalConsonants | contact | Recover consonantal r from the selected root and resolve the competing niṣṭhā proposals at that exact boundary.
theorem contact (x : Input) :
    (replace x).bind (join x) =
      if Eligible x then some (line x.root (short x.root) (initial x.root) (tail x.ending))
      else none := by
  rw [replacement]
  by_cases a : Clear x
  · by_cases b : Direct x <;>
      simp [a,b,Eligible,radical,join,expose,nasal_iff,prohibition_iff,proposed,initial]
  · simp [a,Eligible]

/-! The right-hand consonant now comes from the winning proposal.
The following conversion is used only on the onset and suffix alphabets
s, t, ś, p and n, t, a, v. -/

def phone : Char → Sound
  | 's' => .s | 't' => .t | 'S' => .«ś» | 'p' => .p
  | 'n' => .n | 'v' => .v | _ => .a

def siteL (r : Root) (v c : Char) (rest : Text) : ConsonantChoice.LengthSite :=
  {earlier := r.onset.map phone, focus := if v == 'u' then .u else .i,
   remaining := [.r], right := phone c :: rest.map phone,
   out := if v == 'u' then .uu else .ii}

def lengthen (r : Root) (w : Text) : Option Text :=
  match w.drop r.onset.length with
  | v :: 'r' :: c :: rest =>
    let q := siteL r v c rest
    if ConsonantChoice.longContact q &&
        !ConsonantChoice.inhibitLength {q with out := q.focus} then
      some (w.take r.onset.length ++
        (if q.out == .uu then 'U' else 'I') :: 'r' :: c :: rest)
    else none
  | _ => none

def long (r : Root) := if r = .protect then 'U' else 'I'

theorem length_license (r : Root) (rest : Text) :
    let q := siteL r (short r) (initial r) rest
    ConsonantChoice.longContact q = true ∧
      ConsonantChoice.inhibitLength {q with out := q.focus} = false := by
  intro q
  rw [ConsonantChoice.exactLongContact.iff_spec,Bool.eq_false_iff,Ne,
    ConsonantChoice.exactInhibitLength.iff_spec]
  have h : ConsonantChoice.Hal (phone (initial r)) := by
    apply (ConsonantChoice.hal_iff _).mp
    cases r <;> decide
  constructor
  · refine ⟨⟨⟨rfl,.inl rfl⟩,_,_,rfl,h⟩,?_⟩
    change ConsonantChoice.Longer (if short r == 'u' then .u else .i)
      (if short r == 'u' then .uu else .ii)
    rw [← ConsonantChoice.longer_iff]
    cases r <;> rfl
  · intro b
    have no : ¬ ConsonantChoice.ExceptionRV {q with out := q.focus} := by
      unfold ConsonantChoice.ExceptionRV
      simp only [q,siteL]
      cases r <;> decide
    exact no b.2.2.1

theorem length_result (r : Root) (rest : Text) :
    lengthen r (line r (short r) (initial r) rest) =
      some (line r (long r) (initial r) rest) := by
  obtain ⟨yes,no⟩ := length_license r rest
  simp [lengthen,line,yes,no]
  cases r <;> rfl

def adjacentSite (c : Char) : ClusterChanges.Local :=
  ⟨{src := ClusterChanges.lit .r, target := ClusterChanges.lit (phone c),
    out := [ClusterChanges.lit .r,ClusterChanges.lit .«ṇ»]},0,0⟩

def retroflex (r : Root) (w : Text) : Text :=
  match w.drop r.onset.length with
  | v :: 'r' :: c :: rest =>
    if ClusterChanges.adjacent (adjacentSite c) then
      w.take r.onset.length ++ v :: 'r' :: 'R' :: rest
    else w
  | _ => w

def surface (r : Root) := if r = .protect then 't' else 'R'

theorem retroflex_result (r : Root) (v : Char) (rest : Text) :
    retroflex r (line r v (initial r) rest) = line r v (surface r) rest := by
  have test : ClusterChanges.adjacent (adjacentSite (initial r)) = true ↔ r ≠ .protect := by
    rw [ClusterChanges.exactAdjacent.iff_spec]
    cases r <;> simp [ClusterChanges.AdjacentSpec,ClusterChanges.Cause,adjacentSite,
      initial,phone,ClusterChanges.lit,ClusterChanges.base,B126.Phone.radical]
  simp only [retroflex,line,List.drop_left,List.take_left,test]
  by_cases p : r = .protect <;> simp [p,surface,initial]

structure Trace where
  root : Text
  joined : Text
  lengthened : Text
  deriving DecidableEq

def run (x : Input) : List (Trace × Text) :=
  match replace x with
  | none => []
  | some a =>
    match join x a with
    | none => []
    | some b =>
      match lengthen x.root b with
      | none => []
      | some d => [(⟨a,b,d⟩,x.left ++ retroflex x.root d)]

def stages (x : Input) : Trace :=
  ⟨radical x.root,line x.root (short x.root) (initial x.root) (tail x.ending),
    line x.root (long x.root) (initial x.root) (tail x.ending)⟩

def spelling (x : Input) :=
  x.left ++ line x.root (long x.root) (surface x.root) (tail x.ending)

-- connects: Panini.Certified.FinalConsonants | Panini.Certified.ConsonantChoice | census | Both the surviving t and the new n provide the consonant for lengthening the derived root vowel.
-- connects: Panini.Certified.ConsonantChoice | Panini.Certified.ClusterChanges | census | Inspect the actual lengthened word at the same boundary for retroflexion, preserving the pṝ veto.
theorem census (x : Input) :
    run x = if Eligible x then [(stages x,spelling x)] else [] := by
  have b := contact x
  by_cases a : Clear x
  · rw [replacement,if_pos a,Option.some_bind] at b
    by_cases e : Eligible x
    · rw [if_pos e] at b
      simp [run,replacement,a,b,length_result,retroflex_result,e,stages,spelling]
    · rw [if_neg e] at b
      simp [run,replacement,a,b,e]
  · have e : ¬ Eligible x := fun h => a h.1
    simp [run,replacement,a,e]

/-! A relational reading using lexical classes and literal affix tails.
The same witnesses account for the successive spellings. None of the
tests, intermediate projections or chosen heads occur in this criterion. -/

def Vowels (r : Root) (v d : Char) :=
  (r.onset = ['p'] ∧ v = 'u' ∧ d = 'U') ∨
  (r.onset ≠ ['p'] ∧ v = 'i' ∧ d = 'I')

def Heads (r : Root) (c z : Char) :=
  (r = .protect ∧ c = 't' ∧ z = 't') ∨
  (r ≠ .protect ∧ c = 'n' ∧ z = 'R')

def EndingTail (e : Ending) (a : Text) :=
  (e = .kta ∧ a = ['a']) ∨ (e = .ktavatu ∧ a = ['a','v','a','t'])

def Derives (x : Input) (t : Trace) (w : Text) :=
  x.focus = 'F' ∧ x.grade = none ∧ x.gap = [] ∧
  ∃ v d c z a, Vowels x.root v d ∧ Heads x.root c z ∧ EndingTail x.ending a ∧
    t = ⟨x.root.onset ++ [v,'r'], x.root.onset ++ v :: 'r' :: c :: a,
         x.root.onset ++ d :: 'r' :: c :: a⟩ ∧
    w = x.left ++ (x.root.onset ++ d :: 'r' :: z :: a)

theorem witness (x : Input) (e : Eligible x) : Derives x (stages x) (spelling x) := by
  refine ⟨e.1.1,e.1.2,e.2.1,short x.root,long x.root,initial x.root,surface x.root,
    tail x.ending,?_,?_,?_,rfl,rfl⟩
  · cases x.root <;> simp [Vowels,Root.onset,short,long]
  · cases x.root <;> simp [Heads,initial,surface]
  · rcases e.2.2 with h|h <;> simp [EndingTail,h,tail]

theorem determined (x : Input) (t : Trace) (w : Text) (h : Derives x t w) :
    Eligible x ∧ t = stages x ∧ w = spelling x := by
  obtain ⟨f,g,i,v,d,c,z,a,vow,hd,ending,rfl,rfl⟩ := h
  have vs : v = short x.root ∧ d = long x.root := by
    cases k : x.root <;> simpa [Vowels,k,Root.onset,short,long] using vow
  have hs : c = initial x.root ∧ z = surface x.root := by
    cases k : x.root <;> simpa [Heads,k,initial,surface] using hd
  have es : (x.ending = .kta ∨ x.ending = .ktavatu) ∧ a = tail x.ending := by
    rcases ending with ⟨j,rfl⟩|⟨j,rfl⟩ <;> simp [j,tail]
  rw [vs.1,vs.2,hs.1,hs.2,es.2]
  exact ⟨⟨⟨f,g⟩,i,es.1⟩,rfl,rfl⟩

-- connects: Panini.Certified.EndingChanges | Panini.Certified.ClusterChanges | exact_run | Final ṝ to a complete preinflectional stem with matching vowel, suffix contact and retroflex outcome on every licensed path.
theorem exact_run (x : Input) (t : Trace) (w : Text) :
    (t,w) ∈ run x ↔ Derives x t w := by
  rw [census]
  constructor
  · split
    · rename_i e
      simp only [List.mem_singleton,Prod.mk.injEq]
      rintro ⟨rfl,rfl⟩
      exact witness x e
    · simp
  · intro h
    obtain ⟨e,rfl,rfl⟩ := determined x t w h
    simp [e]

theorem progress (x : Input) : Eligible x ↔ ∃ t w, Derives x t w := by
  constructor
  · exact fun e => ⟨_,_,witness x e⟩
  · rintro ⟨t,w,h⟩
    exact (determined x t w h).1

def grammar : Pass Input Trace Text := ⟨Eligible,Derives,run,exact_run,progress⟩

/-- No search or recursion over derivations. There is one replacement
attempt, at most two contact tests, a length decision with veto and one
retroflexion test. The remaining operations traverse finite lists. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  rw [census]
  split <;> simp

def spread : Input := {root := .spread, left := ['A']}
def shattered : Input := {root := .shatter, left := ['v','i']}
def motion : Input := {root := .move, left := ['s','a','m']}
def protectedRoot : Input := {root := .protect}

theorem examples :
    grammar.outputs spread = ["AstIrRa".toList] ∧
    grammar.outputs shattered = ["viSIrRa".toList] ∧
    grammar.outputs motion = ["samIrRa".toList] ∧
    grammar.outputs protectedRoot = ["pUrta".toList] ∧
    grammar.outputs {protectedRoot with ending := .ktavatu} = ["pUrtavat".toList] ∧
    grammar.outputs {spread with ending := .ktavatu} = ["AstIrRavat".toList] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem veto_wins :
    nasal (frame protectedRoot "pur".toList) = true ∧
    prohibition (frame protectedRoot "pur".toList) = true ∧
    run protectedRoot =
      [(⟨"pur".toList,"purta".toList,"pUrta".toList⟩,"pUrta".toList)] :=
  ⟨rfl,rfl,rfl⟩

theorem controls :
    run {spread with gap := ['i']} = [] ∧
    run {protectedRoot with ending := .other} = [] ∧
    run {motion with focus := 'f'} = [] ∧
    run {shattered with grade := some .guna} = [] ∧
    run {protectedRoot with grade := some .vrddhi} = [] ∧
    "samUrRa".toList ∉ grammar.outputs motion ∧
    "pUrRa".toList ∉ grammar.outputs protectedRoot ∧
    "AstIrna".toList ∉ grammar.outputs spread := by
  rw [examples.2.2.1,examples.2.2.2.1,examples.1]
  exact ⟨rfl,rfl,rfl,rfl,rfl,by decide,by decide,by decide⟩

end Panini.Whole.FinalR
