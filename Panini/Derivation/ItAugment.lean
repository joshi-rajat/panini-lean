import Panini.Batch.B005
import Panini.Batch.B035
import Panini.Batch.B062
import Panini.Batch.B063
import Panini.Batch.B126
import Panini.Batch.B154
import Panini.Batch.B165
import Panini.Batch.B166
import Panini.Batch.B167
import Panini.Batch.B168
import Panini.Batch.B175
import Panini.Batch.B186
import Panini.Batch.B194
import Panini.Batch.B199

/-!
# An optional iṭ and the fate of the two sides of the boundary

Ordinary third-person middle benedictive singular and middle sigmatic
aorist singular or dual. The caller has selected these readings and a
licensed ātmanepada. The six entries below are the two vṛ roots, kṛ,
hṛ and two initial clusters in the upadeśa. For the clusters we take
the nonagentive construction used to illustrate 7.2.43. In the singular
aorist the ciṇ requirement then excludes the sic path altogether.
For the others take agentive middle. No preverb is generated. Outputs
are the verbal part from the root or aṭ onward in SLP1 without accent.
The two vṛ markers are retained even if their outputs coincide.

The comparison concerns these sic paths only. The model does not choose
among all aorist stems, generate ciṇ, select a meaning or license a pada.
We work in saṃhitā. The lexical accent distinction for 7.2.10 and the
marker choices are inputs from the commentary. An augmented ī has the
same trigger class as i but keeps its quantity in the output.

Sources
* Kāśikā on 7.2.35–43 and 75, including both lengths and the dual examples
  https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
* Kāśikā and Nyāsa on 7.2.42–43, especially the original cluster,
  lexical accent, bhāva and karma, and absence of guṇa on the kit path
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.42.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.43.htm
* The kit contrast and the distinction between short stem vowel and iṭ
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.12.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.27.htm
* Ending, augment and boundary operations
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.66.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.102.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.66.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.71.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.59.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.41.htm
-/

namespace Panini.Derivation.ItAugment

open Panini.Batch
open Panini.Batch.B166 (Augment)

inductive Root where
  | vrNg | vrNy | smr | dhvr | kr | hr
  deriving DecidableEq, Repr

def Root.onset : Root → List Sound
  | .vrNg | .vrNy => [.v]
  | .smr => [.s, .m]
  | .dhvr => [.dh, .v]
  | .kr => [.k]
  | .hr => [.h]

def Root.mark : Root → B167.ItMark
  | .vrNg => .ng | .vrNy => .ny | _ => .other

def Root.analysis (r : Root) : B167.Root :=
  { form := ⟨r.onset, .shortR, []⟩, mark := r.mark }

def Root.sounds (r : Root) : List Char := r.onset.map B165.letter ++ ['f']

def Root.lexeme (r : Root) : B166.Lexeme :=
  let name := String.join (r.onset.map fun x => if x = .dh then "dh" else String.singleton (B165.letter x))
  ⟨name ++ "ṛ", match r.mark with | .ng => "ṅ" | .ny => "ñ" | _ => ""⟩

def Root.low : Root → Bool
  | .vrNg | .vrNy => false
  | _ => true

def Root.nonagentive : Root → Bool
  | .smr | .dhvr => true
  | _ => false

inductive Frame where
  | blessing | sicSg | sicDu
  deriving DecidableEq, Repr

def Frame.site : Frame → B167.Site
  | .blessing => .benedictive .atmane
  | _ => .sic .atmane

def Frame.environment : Frame → B166.Environment
  | .blessing => .ling
  | _ => .sicAtmane

def Frame.host : Frame → B063.Affix
  | .blessing =>
    B063.personal .others (.ling .blessing) ⟨.atmane, .third, .sg⟩
  | _ => .otherVerbal "sic" ['c']

def eligible (r : Root) (f : Frame) : Bool :=
  if r.nonagentive && f == .sicSg then
    (B035.cli r.lexeme.base .ordinary (.lungTa .karma)).contains .other
  else true

def code : B062.Sound → Char
  | .a => 'a' | .aa => 'A' | .i => 'i' | .ii => 'I' | .u => 'u' | .e => 'e'
  | .ai => 'E' | .t => 't' | .th => 'T' | .dh => 'D' | .jh => 'J' | .s => 's'
  | .n => 'n' | .m => 'm' | .v => 'v' | .h => 'h' | .r => 'r' | .y => 'y'

def lingInput (s : B062.Sense) : List Char :=
  (B062.ling s .atma .prathama .sg).sounds.map code

def Frame.body : Frame → List Char
  | .blessing => B168.firstPass .benedictive (lingInput .benediction)
  | .sicSg | .sicDu => B168.Affix.body (.sic .atma)

def Frame.ending : Frame → List Char
  | .blessing => []
  | .sicSg => (B062.secondary .atma .prathama .sg).map code
  | .sicDu => (B062.secondary .atma .prathama .du).map code

def defaultIt (f : Frame) : B166.Augment :=
  let cl := if B063.Class.ardhadhatuka ∈ B063.classes .ordinary f.host then
      B166.SuffixClass.ardha else .sarva
  B166.usualIt cl (f.body.map fun x => if x = 'I' then "ī" else String.singleton x)

/-- No local answer in 7.2.42–43 leaves the ordinary eligibility and
accent checks in force. Optionality is decided before quantity. -/
def license (r : Root) (f : Frame) : Option B167.License :=
  if !eligible r f then none
  else if defaultIt f = .zero then some .blocked
  else
    let low := B165.lexicalBar (B165.root (String.mk r.sounds) .unmarked r.low)
    (B167.choose r.analysis f.site).or (some (if low then .blocked else .required))

def paths (r : Root) (f : Frame) : List Augment :=
  let lengths := B166.lengths r.lexeme f.environment .ordinary
  match license r f with
  | none => []
  | some .blocked => [.zero]
  | some .optional => .zero :: lengths
  | some .required => lengths

-- connects: Panini.Batch.B062 | Panini.Batch.B168 | ling_pair | Only the benedictive keeps both nonfinal s sounds of this shared middle ending.
-- coverage: 3.4.102 | ling_pair | The third singular liṅ has the sīy augment in ātmanepada.
-- coverage: 3.4.107 | ling_pair | The t of ta receives a separate s in the liṅ analysis.
-- coverage: 7.2.79 | ling_pair | Both s sounds are removed in the potential, unlike the benedictive.
theorem ling_pair :
    lingInput .potential = lingInput .benediction ∧
    B168.firstPass .optative (lingInput .potential) = "Iyta".toList ∧
    Frame.blessing.body = "sIysta".toList := by decide

-- connects: Panini.Batch.B063 | Panini.Batch.B166 | host_guard | Ordinary sic and benedictive liṅ both pass the ārdhadhātuka and val guards.
-- coverage: 3.4.114 | host_guard | Sic belongs to the non-śit verbal remainder here.
-- coverage: 3.4.116 | host_guard | The benedictive exception supplies ārdhadhātuka at the middle third singular.
-- coverage: 7.2.35 | host_guard | Both s-initial hosts license ordinary iṭ before the lexical checks.
theorem host_guard (f : Frame) :
    B063.classes .ordinary f.host = [.ardhadhatuka] ∧ f.body.head? = some 's' ∧
    defaultIt f = .i := by cases f <;> decide

-- connects: Panini.Batch.B035 | Panini.Batch.B167 | cin_exclusion | A possible local iṭ decision is unusable when the preceding choice requires ciṇ.
-- coverage: 3.1.66 | cin_exclusion | In the two supplied nonagentive readings the singular luṅ ta excludes the sic path.
theorem cin_exclusion (r : Root) (f : Frame) :
    paths r f = [] ↔ (r = .smr ∨ r = .dhvr) ∧ f = .sicSg := by
  cases r <;> cases f <;> decide

-- connects: Panini.Batch.B165 | Panini.Batch.B167 | availability | The two originally clustered roots escape the accent prohibition where kṛ and hṛ do not.
-- coverage: 7.2.10 | availability | The two short ṛ monosyllables kṛ and hṛ retain the anudātta prohibition.
-- coverage: 7.2.42 | availability | The two marked vṛ roots have optional iṭ in these middle frames.
-- coverage: 7.2.43 | availability | The taught onsets sm and dhv restore the iṭ option in the eligible readings.
theorem availability (r : Root) (f : Frame) :
    license r f =
      if eligible r f then
        if r = .kr ∨ r = .hr then some .blocked else some .optional
      else none := by cases r <;> cases f <;> decide

-- connects: Panini.Batch.B166 | Panini.Batch.B167 | paths_eq | Optional presence allows two quantities only for vṛ before middle sic.
-- coverage: 7.2.38 | paths_eq | Vṛṅ and vṛñ allow both lengths on the augmented middle sic branch.
-- coverage: 7.2.39 | paths_eq | A benedictive can retain short iṭ without allowing long ī.
theorem paths_eq (r : Root) (f : Frame) :
    paths r f =
      if eligible r f then
        if r = .kr ∨ r = .hr then [.zero]
        else if (r = .vrNg ∨ r = .vrNy) ∧ f ≠ .blessing then [.zero, .i, .longI]
        else [.zero, .i]
      else [] := by cases r <;> cases f <;> decide

/-! ## From the decision to a verbal form -/

def initial : Augment → Sound
  | .zero => .s
  | .i | .longI => .i

def insert : Augment → List Char
  | .zero => []
  | .i => ['i']
  | .longI => ['I']

def status (r : Root) (f : Frame) (a : Augment) : B005.Status :=
  (B005.finite ⟨r.onset, .«ṛ», []⟩
    (if f = .blessing then .ling else .sic) true (initial a) .other).2

def hostAfter (r : Root) (f : Frame) (a : Augment) : B175.Affix :=
  let sounds := insert a ++ f.body
  { kind := .ardha, first := sounds.headD 's', rest := sounds.tail
    mark := if status r f a = .kit then .kit else .free }

def graded (r : Root) (f : Frame) (a : Augment) : List Char :=
  B175.regular r.sounds .simple (hostAfter r f a)

-- connects: Panini.Batch.B167 | Panini.Batch.B005 | kit_iff | Either licensed augmented onset escapes kit while the bare s receives it.
-- coverage: 1.2.12 | kit_iff | The jhal condition after final short ṛ sees the actual augmented or bare beginning.
theorem kit_iff (r : Root) (f : Frame) :
    ∀ a ∈ paths r f, (status r f a = .kit ↔ a = .zero) ∧
      (hostAfter r f a).text = insert a ++ f.body := by
  cases r <;> cases f <;> decide

-- connects: Panini.Batch.B005 | Panini.Batch.B175 | grade_eq | Effective kit keeps ṛ intact exactly on the unaugmented boundary.
-- coverage: 7.3.84 | grade_eq | Guṇa supplies ar on both augmented paths of these final ṛ bases.
theorem grade_eq (r : Root) (f : Frame) (a : Augment) :
    graded r f a = r.onset.map B165.letter ++
      (if a = .zero then ['f'] else ['a','r']) := by
  cases r <;> cases f <;> cases a <;> decide

/-- The glide of sīy meets the s supplied by suṭ. -/
def reduceLing : List Char → List Char
  | 's' :: 'I' :: 'y' :: 's' :: rest =>
    ['s','I'] ++ (B126.glideResidue (.p .y) [.p .s]).map
      (fun x => B165.letter x.radical) ++ 's' :: rest
  | xs => xs

-- connects: Panini.Batch.B062 | Panini.Batch.B126 | glide | The onset of the suṭ-bearing body makes retention of y impossible.
-- coverage: 6.1.66 | glide | Delete the single y before s at the benedictive boundary.
theorem glide : reduceLing Frame.blessing.body = "sIsta".toList := by decide

/-- Just the neighbors consulted by the sic deletion test. The
quantity of an iṭ is retained in `insert`. Both its quantities are
outside the aṅga, so neither licenses deletion under 8.2.27. -/
def drops (stem : List Char) (a : Augment) (f : Frame) : Bool :=
  match f.body, f.ending with
  | ['s'], next :: _ =>
    let left : B186.Before :=
      if a ≠ .zero then .it []
      else if stem.getLast? = some 'f' then .anga [] (.basic .«ṛ»)
      else .anga [] (.basic .r)
    let right : B186.After :=
      if next = 'A' then .suffix .«ā» [] else .suffix (.basic .t) []
    B186.neighbors left right
  | _, _ => false

-- connects: Panini.Batch.B175 | Panini.Batch.B186 | sic_loss | Only an ungraded bare ṛ and following ta allow sic deletion.
-- coverage: 8.2.27 | sic_loss | The initial ā of the dual blocks the deletion licensed by t, while iṭ is outside the aṅga.
theorem sic_loss (r : Root) (f : Frame) (a : Augment) :
    drops (graded r f a) a f = true ↔ f = .sicSg ∧ a = .zero := by
  cases r <;> cases f <;> cases a <;> decide

/-- Only the immediate left neighbors of s in this inventory. -/
def neighbor : Char → B194.Phone
  | 'f' => .sound .«ṛ»
  | 'i' | 'I' => .sound .i
  | 'r' => .sound .r
  | _ => .sound .a

/-- Scan only suffixal material, beginning with the last stem segment.
This protects the lexical s of smṛ. The first two patterns prohibit
an operation at the end of the word. -/
def retroflex : Char → List Char → List Char
  | _, [] => []
  | _, [last] => [last]
  | left, x :: y :: xs =>
    let out := if x = 's' then
        B165.letter ((B194.internal .affix [neighbor left] []).pick false)
      else x
    out :: retroflex out (y :: xs)

def agree : List Char → List Char
  | [] => []
  | 'z' :: 't' :: xs =>
    let p := B199.contact .internal .retroflex .sib .dental (.stop .first)
    B165.letter p.1 :: B165.letter p.2 :: agree xs
  | x :: xs => x :: agree xs

def endingAfter (stem : List Char) (f : Frame) (a : Augment) : List Char :=
  let host := if drops stem a f then [] else reduceLing f.body
  agree (retroflex (stem.getLast?.getD 'a') (insert a ++ host ++ f.ending))

-- connects: Panini.Batch.B194 | Panini.Batch.B199 | ending_eq | A surviving ṣ adjacent to t changes that stop, whereas ṣ before ā in the dual stays separate.
-- connects: Panini.Batch.B186 | Panini.Batch.B194 | ending_eq | Deleted sic cannot trigger the retroflexion seen after iṭ.
-- coverage: 8.3.57 | ending_eq | The effective neighbors ṛ, i and ī all trigger the internal change in this sample.
-- coverage: 8.3.59 | ending_eq | Surviving s in both hosts including the two liṅ sites is affixal.
-- coverage: 8.4.41 | ending_eq | Internal ṣ and t give the pair ṣṭ in the benedictive and the augmented singular aorist.
theorem ending_eq (r : Root) (f : Frame) (a : Augment) :
    endingAfter (graded r f a) f a = insert a ++
      match f with
      | .blessing => "zIzwa".toList
      | .sicSg => if a = .zero then "ta".toList else "zwa".toList
      | .sicDu => "zAtAm".toList := by
  cases r <;> cases f <;> cases a <;> decide

def core (r : Root) (f : Frame) (a : Augment) : List Char :=
  let stem := graded r f a
  stem ++ endingAfter stem f a

/-- The flag controls only the aorist augment. It records the external
māṅ condition, without adding the particle to the spelling. -/
def realize (r : Root) (f : Frame) (mang : Bool) (a : Augment) : String :=
  let xs := core r f a
  String.mk (if f = .blessing then xs else
    (B154.augment .ordinary mang .lun (xs.headD 'a') xs.tail).1)

def forms (r : Root) (f : Frame) (mang : Bool := false) : List String :=
  (paths r f).map (realize r f mang)

-- connects: Panini.Batch.B154 | Panini.Batch.B167 | independent_augments | The māṅ condition controls initial a on every iṭ branch without removing any such branch.
-- coverage: 6.4.71 | independent_augments | Ordinary luṅ has initial a before the consonantal root.
-- coverage: 6.4.74 | independent_augments | Māṅ suppresses initial a but leaves all the internal choices unchanged.
theorem independent_augments (r : Root) (f : Frame) (h : f ≠ .blessing) :
    forms r f false = (forms r f true).map (fun s => "a" ++ s) := by
  cases f <;> first | contradiction | cases r <;> decide

/-! ## Inversion and tested contrasts -/

/-- Recover only the visible distinctions. The two vṛ roots cannot be
separated by their sounds. The māṅ flag is observable only in luṅ. -/
structure Visible where
  onset : List Char
  frame : Frame
  initialA : Bool
  augment : Augment
  deriving DecidableEq

def read (w : String) : Visible :=
  let xs := w.toList
  let initialA := xs.head? == some 'a'
  let body := if initialA then xs.tail else xs
  let onset := body.takeWhile fun x => x != 'f' && x != 'a'
  let f := if xs.contains 'A' then Frame.sicDu
    else if xs.reverse.take 5 == "awzIz".toList then .blessing else .sicSg
  let a := if xs.contains 'f' then Augment.zero
    else if xs.contains 'i' then .i else .longI
  ⟨onset, f, initialA, a⟩

theorem recover (r : Root) (f : Frame) (m : Bool) :
    ∀ a ∈ paths r f, read (realize r f m a) =
      ⟨r.onset.map B165.letter, f, f != .blessing && !m, a⟩ := by
  cases r <;> cases f <;> cases m <;> decide

/-- Rereading a spelling does not by itself accept it. Replaying the
recovered path must return exactly the observed word. -/
theorem forms_iff (r : Root) (f : Frame) (m : Bool) (w : String) :
    w ∈ forms r f m ↔ (read w).augment ∈ paths r f ∧
      realize r f m (read w).augment = w := by
  rw [forms, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [recover r f m a ha]
    exact ⟨ha, rfl⟩
  · exact fun ⟨ha, hw⟩ => ⟨_, ha, hw⟩

theorem two_entries (r s : Root) :
    r.onset = s.onset ↔ r = s ∨ (r = .vrNg ∧ s = .vrNy) ∨ (r = .vrNy ∧ s = .vrNg) := by
  cases r <;> cases s <;> decide

theorem visible_iff (r s : Root) (f g : Frame) (m n : Bool) (w : String)
    (h : w ∈ forms r f m) :
    w ∈ forms s g n ↔
      r.onset = s.onset ∧ f = g ∧ (f ≠ .blessing → m = n) := by
  constructor
  · intro h'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp h'
    have same := congrArg read eq
    rw [recover s g n b hb, recover r f m a ha, Visible.mk.injEq] at same
    obtain ⟨ho, rfl, hi, _⟩ := same
    refine ⟨?_, rfl, ?_⟩
    · revert ho
      cases r <;> cases s <;> decide
    · cases g <;> cases m <;> cases n <;> first | decide | contradiction
  · rintro ⟨ho, rfl, hm⟩
    have same : forms s f m = forms r f m := by
      rcases (two_entries r s).mp ho with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      all_goals cases f <;> cases m <;> decide
    by_cases hf : f = .blessing
    · subst f
      have : forms s .blessing n = forms s .blessing m := rfl
      rwa [this, same]
    · rwa [← hm hf, same]

theorem distinct (r : Root) (f : Frame) (m : Bool) :
    (forms r f m).Nodup ∧ (forms r f m).length = (paths r f).length := by
  cases r <;> cases f <;> cases m <;> decide

theorem examples :
    forms .vrNg .blessing = ["vfzIzwa", "varizIzwa"] ∧
    forms .vrNg .sicSg = ["avfta", "avarizwa", "avarIzwa"] ∧
    forms .kr .sicSg = ["akfta"] ∧ forms .hr .sicDu = ["ahfzAtAm"] ∧
    forms .smr .sicDu = ["asmfzAtAm", "asmarizAtAm"] ∧
    forms .dhvr .blessing = ["DvfzIzwa", "DvarizIzwa"] ∧
    "avarizta" ∉ forms .vrNg .sicSg ∧ "varIzIzwa" ∉ forms .vrNg .blessing ∧
    "asmarizwa" ∉ forms .smr .sicSg ∧ "akarizwa" ∉ forms .kr .sicSg := by
  decide

/-! ## San and the difference between lexical and derived ṝ

This comparison stops at the suffix onset before reduplication or
retroflexion. Unlike the finite forms it includes three lexically
long-vowel roots. Kṛ and hṛ keep their upadeśa quantity for this test.
We follow the Kāśikā on 7.2.41 and 75. For kirati and girati the later
rule supplies short iṭ alone, displacing both earlier options. Feeding
that result back through the earlier length rule would overgenerate.
-/

inductive SanRoot where
  | vrNg | vrNy | kr | hr | cross | scatter | swallow
  deriving DecidableEq, Repr

def SanRoot.source : SanRoot → String × B166.Lexeme
  | .vrNg => (String.mk Root.vrNg.sounds, Root.vrNg.lexeme)
  | .vrNy => (String.mk Root.vrNy.sounds, Root.vrNy.lexeme)
  | .kr => (String.mk Root.kr.sounds, Root.kr.lexeme)
  | .hr => (String.mk Root.hr.sounds, Root.hr.lexeme)
  | .cross => ("tF", ⟨"tṝ", ""⟩)
  | .scatter => ("kF", ⟨"kṝ", ""⟩)
  | .swallow => ("gF", ⟨"gṝ", ""⟩)

def priorSan (r : SanRoot) : List Augment :=
  let choice := B165.itChoice (B165.root r.source.1) .san .other
  B165.choose .zero .i choice

def ordinarySan (r : SanRoot) : List Augment :=
  B166.sanChoices r.source.2 (priorSan r)

def san (r : SanRoot) : List String :=
  let root := B168.plain r.source.1
  match B168.augment root root.sounds.toList .san with
  | some (_, suffix) => [String.mk suffix]
  | none => (ordinarySan r).map fun a => String.mk (insert a ++ B168.Affix.body .san)

-- connects: Panini.Batch.B165 | Panini.Batch.B166 | san_history | The eka and uk prohibition gives way to an optional augment with two quantities only in the selected family.
-- coverage: 7.2.12 | san_history | The sampled one-vowel ṛ and ṝ bases all initially exclude iṭ before san.
-- coverage: 7.2.41 | san_history | Vṛ and the lexically long bases provisionally gain three san alternatives, unlike kṛ and hṛ.
theorem san_history (r : SanRoot) :
    priorSan r = [.zero] ∧
    ordinarySan r = (if r = .kr ∨ r = .hr then [.zero] else [.zero, .i, .longI]) := by
  cases r <;> decide

-- connects: Panini.Batch.B166 | Panini.Batch.B168 | kiradi_priority | On kirati and girati the later specific insertion removes the bare and long alternatives together.
-- coverage: 7.2.75 | kiradi_priority | Two kirādi members take mandatory short iṭ against the earlier three paths of tṝ and vṛ.
theorem kiradi_priority (r : SanRoot) :
    san r =
      if r = .scatter ∨ r = .swallow then ["isa"]
      else if r = .kr ∨ r = .hr then ["sa"] else ["sa", "isa", "Isa"] := by
  cases r <;> decide

theorem no_relengthening (r : SanRoot) :
    (.longI ∈ ordinarySan r ∧ "Isa" ∉ san r) ↔ r = .scatter ∨ r = .swallow := by
  cases r <;> decide

end Panini.Derivation.ItAugment
