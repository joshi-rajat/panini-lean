import Panini.Derivation.KyapSelection
import Panini.Whole.EarlyOverride
import Panini.Certified.ClassMarkers
import Panini.Certified.AccentBases

/-!
# The two solar kyap readings through the spouse exception

Kāśikā on 3.1.114, the solar clause after the sacrifice, gives sūryaḥ
from sṛ and sū. Nyāsa identifies motion and impelling. This agrees with
KyapSelection.solar_ambiguity for this example.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.114.htm

Kāśikā on 4.1.48, final supplement after gopālakādi, has divine sūryā.
The closing Nyāsa explicitly cites the two kyap analyses, distinguishes
cāp from the identically sounding ṭāp by accent, and gives human sūrī
with ṅīṣ and y loss. We use the Nyāsa's long ū for this last form.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.48.htm
Kāśikā on 6.4.149, viṣayaparigaṇana, and the opening Nyāsa on the
shared ī trigger. Test both losses against the original penult window.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.149.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
Kāśikā on citaḥ, final accent of the combined domain.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.163.htm

The input supplies a solar designation reused as a male name, the
source analysis and directed spouse naming links. Each pair says which
man's designation motivates which woman's name. No inference about
marriage or divinity is made from a spelling. Only principal feminine
individuals in the ordinary register are considered. EarlyOverride leaves
divine Sūryā out of scope and stops before y loss. Here the special cāp
is a commentary supplement, not a use of the unrelated 4.1.74.

Beyond those citations the direct cells are predictions, including the
unaccented collision of human nominative plural sūryaḥ with the male
singular. The new y there is from ī. The āp dual takes śī instead.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.18.htm
Numbers describe grammatical cells, with no claim of multiple divinities.
Pitch below records only the independent c-marked grant on the stem.
No vocative, sentence accent or external sandhi.
-/

namespace Panini.Whole.YaWitness

open Batch Certified Derivation
open B037 (FixedRoot)
open B160 (Direct Count)

structure Input where
  root : FixedRoot
  prior : List String := []
  role : ClassMarkers.ReadingRole := .agent
  member : Option String := none
  man : Nat
  woman : Nat
  links : List (Nat × Nat)
  divine : Bool

def key : FixedRoot → String
  | .sr => "sṛ.move" | .longSu => "sū.impel" | .su => "su.press"
  | .vad => "vad.speak" | .ruc => "ruc.please" | .gup => "gup.protect"
  | .pac => "pac" | .vyath => "vyath"

def query (x : Input) (w : String) :
    ClassMarkers.Query ClassMarkers.Interpretation ClassMarkers.Form :=
  let h : ClassMarkers.Host := ⟨key x.root,x.prior⟩
  ⟨h,⟨x.role,.sun,x.member⟩,h,ClassMarkers.kyap w⟩

def Qualified (x : Input) : Prop :=
  x.prior = [] ∧ x.role = .agent ∧ x.member = none ∧
  x.man ≠ x.woman ∧ (x.man,x.woman) ∈ x.links

def Eligible (x : Input) : Prop :=
  (x.root = .sr ∨ x.root = .longSu) ∧ Qualified x

def admits (x : Input) (w : String) :=
  ClassMarkers.run ClassMarkers.fixedKyap (query x w) &&
    x.man != x.woman && x.links.contains (x.man,x.woman)

theorem admits_iff (x : Input) (w : String) :
    admits x w ↔ Eligible x ∧ w = "sūrya" := by
  have keys : (key x.root = "sṛ.move" ∨ key x.root = "sū.impel") ↔
      (x.root = .sr ∨ x.root = .longSu) := by cases x.root <;> decide
  simp [admits,ClassMarkers.exactFixedKyap.iff_spec,ClassMarkers.FixedKyap,query,
    ClassMarkers.same,ClassMarkers.answer,ClassMarkers.kyap,keys,Eligible,Qualified,
    and_assoc,and_comm,and_left_comm]

def bases (x : Input) :=
  (B037.lexicalSeries x.root .bare .solar).filter fun p => admits x p.2

theorem issued {x : Input} (h : Eligible x) :
    bases x = [(.kyap,"sūrya")] := by
  have a := (admits_iff x "sūrya").mpr ⟨h,rfl⟩
  have eq : B037.lexicalSeries x.root .bare .solar = [(.kyap,"sūrya")] := by
    rcases h.1 with e|e <;> rw [e] <;> rfl
  simp [bases,eq,a]

theorem rejected {x : Input} (h : ¬Eligible x) : bases x = [] := by
  have no (w : String) : admits x w = false :=
    Bool.eq_false_iff.mpr (fun g => h ((admits_iff x w).mp g).1)
  simp [bases,no]

-- connects: Panini.Derivation.KyapSelection | Panini.Certified.ClassMarkers | bridge | The masculine citation becomes usable as a designation only on the linked unprefixed agent reading.
theorem bridge (x : Input) :
    bases x ≠ [] ↔
      (.kyap,"sūryaḥ") ∈ KyapSelection.sun x.root .nom .sg ∧ Qualified x := by
  rw [(KyapSelection.solar_ambiguity x.root .nom .sg).2]
  by_cases h : Eligible x
  · exact iff_of_true (by rw [issued h]; decide) h
  · exact iff_of_false (by rw [rejected h]; simp) h

/-! The spouse relation was checked at the occurrence level in bases.
The title test receives the actual kyap stem and the woman's status. -/

def title (s : String) (d : Bool) : EarlyOverride.Input :=
  {s := {word := s, maleTitle := true, krt := true, link := .throughMale, deity := d}}

inductive Ending where
  | ngis | cap | tap
  deriving DecidableEq

def choose (s : String) (d : Bool) : Ending :=
  if EarlyOverride.test (title s d) .title then .ngis
  else if s == "sūrya" && d then .cap else .tap

-- connects: Panini.Whole.EarlyOverride | Panini.Certified.FeminineAffixes | priority | At the divine exclusion use the cāp supplement instead of an automatic short-a fallback.
theorem priority (d : Bool) :
    EarlyOverride.choices (title "sūrya" d) = (if d then [] else [.direct]) ∧
    choose "sūrya" d = (if d then .cap else .ngis) := by
  have grant : EarlyOverride.test (title "sūrya" d) .title ↔ d = false := by
    rw [EarlyOverride.test,FeminineAffixes.exactTitle.iff_spec]
    have a : FeminineAffixes.Ends (title "sūrya" d).s 'a' :=
      ⟨"sūry".toList,rfl⟩
    simp only [FeminineAffixes.titleSpec,EarlyOverride.plain,a]
    simp [title,FeminineAffixes.Principal,FeminineAffixes.Appends]
  constructor
  · cases d <;> rfl
  · cases d <;> simp [choose,grant]

def taught : Ending → List B008.Phone
  | .ngis => ClassStem.source .ngis
  | .tap => ClassStem.source .tap
  | .cap => [.c (.stop .palatal .voiceless),B008.oral .aa,ClassStem.pa]

def analysis (a : Ending) := Markers.parse (.affix false false) (taught a)
def exposed (a : Ending) := Markers.spell (Markers.audible (analysis a))
def marks (a : Ending) := Markers.spell (Markers.deleted (analysis a))

def slp (s : String) := s.toList.map fun
  | 'ū' => 'U' | 'ā' => 'A' | 'ī' => 'I' | 'ṭ' => 'w' | 'ṅ' => 'N' | 'ṣ' => 'z'
  | c => c

def environment (a : Ending) : StemEndings.Next :=
  {tag := if a = .ngis then .feminineNi else .any, taddhita := false,
   exposed := slp (exposed a)}

def bha (a : Ending) :=
  let suffix : Bases.Suffix :=
    { family := .afterSupThroughKap (Markers.spell (taught a))
      onset := if exposed a = "ī" then .i else .a
      markers := match a with
        | .cap => [.c,.p] | .ngis => [.«ṅ»,.«ṣ»] | .tap => [.«ṭ»,.p] }
  Bases.classify Bases.bha ⟨[.a],some suffix,.bha⟩

/-- The last three phones r y a coincide in IAST and SLP1. Convert the
preceding flank separately and preserve the original lexical identity. -/
def ySite (a : Ending) (left : String) (p y v : Char) : StemEndings.YSite :=
  {bha := bha a, entry := String.mk (slp left ++ [p,y,v]),
   before := slp left, prior := p, target := y, rest := [v], origin := .base,
   following := environment a, out := slp left ++ [p,v]}

def dropA (s : String) (v : Char) (a : Ending) :=
  StemEndings.elideAI ⟨bha a,(slp s).dropLast,v,environment a,(slp s).dropLast⟩

-- connects: Panini.Derivation.Markers | Panini.Certified.StemEndings | losses | The parsed affix controls both deletions. Testing y after removal of the final vowel would lose the penultimate site.
theorem losses (a : Ending) :
    (dropA "sūrya" 'a' a ↔ a = .ngis) ∧
    (StemEndings.lexical (ySite a "sū" 'r' 'y' 'a') ↔ a = .ngis) ∧
    StemEndings.lexical {ySite a "sū" 'r' 'y' 'a' with rest := [],out := "sUr".toList}
      = false := by
  rw [dropA,StemEndings.exactAI.iff_spec,StemEndings.exactLexical.iff_spec]
  cases a <;> simp [StemEndings.LexicalSites,StemEndings.RemovedY,StemEndings.Ni,
    ySite,environment] <;> decide

/-- These two tags are representatives for the residual āp and ṅī
paradigms only. The actual historical suffix stays in the trace. -/
abbrev Body := String × B063.Stri

def edit (s : String) (a : Ending) : Option Body := do
  let v :: y :: p :: rev := s.toList.reverse | none
  guard (v == 'a')
  let left := String.mk rev.reverse
  let cut := StemEndings.lexical (ySite a left p y v)
  let front := left ++ String.singleton p ++ (if cut then "" else String.singleton y)
  if dropA s v a && exposed a == "ī" then return (front,.ngip)
  if !dropA s v a && exposed a == "ā" then return (front,.tap)
  none

theorem edited (a : Ending) :
    edit "sūrya" a = some (if a = .ngis then ("sūr",.ngip) else ("sūry",.tap)) := by
  cases a <;> rfl

def accent (a : Ending) (b : Body) (p : B132.Pattern) : AccentBases.Ask :=
  ⟨{base := String.mk (slp (Feminine.stem b.1 b.2)),markers := slp (marks a)},p⟩

-- connects: Panini.Derivation.Markers | Panini.Certified.AccentBases | cit_iff | Reading the deleted c distinguishes two identical ā residues at the full two-vowel stem.
theorem cit_iff (a : Ending) (b : Body) (h : edit "sūrya" a = some b)
    (p : B132.Pattern) :
    AccentBases.cit (accent a b p) ↔ a = .cap ∧ p = [.low,.udatta] := by
  rw [edited,Option.some.injEq] at h
  subst b
  rw [AccentBases.exactCit.iff_spec]
  cases a
  · exact iff_of_false (fun e => (by decide : 'c' ∉ slp (marks .ngis)) e.1)
      (fun e => by cases e.1)
  · exact ⟨fun e => ⟨rfl,e.2.2.2⟩,fun e =>
      ⟨(by decide : 'c' ∈ slp (marks .cap)),rfl,(by decide : 1 < 2),e.2⟩⟩
  · exact iff_of_false (fun e => (by decide : 'c' ∉ slp (marks .tap)) e.1)
      (fun e => by cases e.1)

structure Trace where
  origin : B037.Affix
  source : String
  suffix : Ending
  stem : String
  cit : Bool
  deriving DecidableEq

def finish (d : Bool) (c : Direct) (n : Count) (f : B037.Form) : List (Trace × String) :=
  let a := choose f.2 d
  (edit f.2 a).toList.flatMap fun b =>
    let t : Trace := ⟨f.1,f.2,a,Feminine.stem b.1 b.2,
      AccentBases.cit (accent a b [.low,.udatta])⟩
    (Feminine.inflect b.1 b.2 c n).map (t,·)

def trace (d : Bool) : Trace :=
  if d then ⟨.kyap,"sūrya",.cap,"sūryā",true⟩
  else ⟨.kyap,"sūrya",.ngis,"sūrī",false⟩

def surface (d : Bool) (c : Direct) (n : Count) : String :=
  if d then "sūry" ++ Feminine.tail .tap c n
  else "sūr" ++ Feminine.tail .ngip c n

theorem realized (d : Bool) (c : Direct) (n : Count) :
    finish d c n (.kyap,"sūrya") = [(trace d,surface d c n)] := by
  simp only [finish,(priority d).2,edited]
  cases d <;> simp [Feminine.inflect_eq,trace,surface]
  · exact ⟨rfl,Bool.eq_false_iff.mpr (fun h =>
      (by decide : Ending.ngis ≠ .cap) ((cit_iff .ngis _ (edited .ngis) _).mp h).1)⟩
  · exact ⟨rfl,(cit_iff .cap _ (edited .cap) _).mpr ⟨rfl,rfl⟩⟩

def forms (c : Direct) (n : Count) (x : Input) :=
  (bases x).flatMap (finish x.divine c n)

def Reading (c : Direct) (n : Count) (x : Input) (t : Trace) (w : String) :=
  Eligible x ∧ t = trace x.divine ∧ w = surface x.divine c n

-- connects: Panini.Certified.ClassMarkers | Panini.Certified.StemEndings | complete | Both solar sources enter the same spouse contrast in every direct cell, retaining y only before cāp.
-- connects: Panini.Whole.EarlyOverride | Panini.Derivation.Feminine | complete | Extend the human title and the excluded divine case to both direct rows, tracking the actual suffix independently of the surviving family.
theorem complete (c : Direct) (n : Count) (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ forms c n x ↔ Reading c n x t w := by
  by_cases h : Eligible x
  · simp [forms,issued h,realized,Reading,h]
  · simp [forms,rejected h,Reading,h]

def grammar (c : Direct) (n : Count) : Pass Input Trace String where
  accepts := Eligible
  allows := Reading c n
  run := forms c n
  checked := complete c n
  progress _ := ⟨fun h => ⟨_,_,h,rfl,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

theorem progress (c : Direct) (n : Count) (x : Input) :
    forms c n x ≠ [] ↔ Eligible x := ((grammar c n).productive x).symm

/-- One lexical proposal, a finite relation scan, one marker parse,
two edits on the same window and one direct cell. No retries. -/
theorem bound (c : Direct) (n : Count) (x : Input) : (forms c n x).length ≤ 1 := by
  by_cases h : Eligible x
  · simp [forms,issued h,realized]
  · simp [forms,rejected h]

-- connects: Panini.Derivation.Feminine | Panini.Derivation.KyapSelection | collision | The male solar singular recurs only in the human nominative plural, where the visible y is due to inflection.
theorem collision (x : Input) (c : Direct) (n : Count) :
    "sūryaḥ" ∈ (grammar c n).outputs x ↔
      (.kyap,"sūryaḥ") ∈ KyapSelection.sun x.root .nom .sg ∧ Qualified x ∧
      x.divine = false ∧ c = .nom ∧ n = .pl := by
  have spell (d : Bool) : "sūryaḥ" = surface d c n ↔
      d = false ∧ c = .nom ∧ n = .pl := by cases d <;> cases c <;> cases n <;> decide
  rw [Pass.realizes,(KyapSelection.solar_ambiguity x.root .nom .sg).2]
  change (∃ t, Reading c n x t "sūryaḥ") ↔ _
  simp [Reading,Eligible,spell,and_assoc]

def sample (r : FixedRoot) (d : Bool) : Input :=
  {root := r,man := 2,woman := 9,links := [(2,9)],divine := d}

theorem examples :
    (grammar .nom .sg).outputs (sample .sr false) = ["sūrī"] ∧
    (grammar .nom .sg).outputs (sample .longSu true) = ["sūryā"] ∧
    (grammar .acc .du).outputs (sample .sr false) = ["sūryau"] ∧
    (grammar .acc .du).outputs (sample .sr true) = ["sūrye"] ∧
    (grammar .nom .pl).outputs (sample .longSu false) = ["sūryaḥ"] := by decide

theorem controls :
    forms .nom .sg {sample .sr false with links := [(9,2)]} = [] ∧
    forms .nom .sg {sample .sr false with role := .object} = [] ∧
    forms .nom .sg (sample .su true) = [] ∧
    (grammar .nom .sg).outputs (sample .sr true) ≠ ["sūrī"] ∧
    edit "sūrya" .tap = edit "sūrya" .cap ∧
    AccentBases.cit (accent .tap ("sūry",.tap) [.low,.udatta]) = false ∧
    AccentBases.cit (accent .cap ("sūry",.tap) [.low,.udatta]) = true := by decide

end Panini.Whole.YaWitness
