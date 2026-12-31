import Panini.Certified.ClassMarkers
import Panini.Certified.KrtQualifications
import Panini.Certified.Coordination
import Panini.Certified.CompoundPitch
import Panini.Certified.AccentRemainders
import Panini.Derivation.ObjectRoots
import Panini.Whole.Pass
import Panini.Whole.CompoundText

/-!
# From an object and its predicate to an accented aṇ compound

Follow the Kāśikā on 6.2.66 and 75–78. The Nyāsa explicitly says that
75 already suffices for an appointed keeper. The point of 78 is the
extension to unappointed keepers. The kṛñ exclusion applies to 76–77.
A naming reading can reuse the same underlying agent formation.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.75.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.78.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
* https://jainqq.org/explore/003300/321 (pāl, the protective curādi entry)

The small lexicon restricts the root-object combinations to examples
from 75–78. It includes negative examples for accent. Usage, direction
of dependencies, syntactic role and interpretation are supplied by the
analysis. Assume a conventional unprefixed formation outside other
suffix, stem and accent exceptions. The protective entry takes its
post-ṇi-loss radical pāl as lexical data. The object stems are ready
for consonant contact. No external inflection, dependent svarita,
homonym resolution or verification of real-world appointments.
We return the stem with U+0301 immediately following the high vowel.
The inventory contains no ai/au, so each vowel has one IAST character.
-/

namespace Panini.Whole.KeeperTone
open Certified Batch Derivation

inductive Noun where
  | go | tanti | yava | vatsa | chatra | tunira | tantu | vala | kumbha | ratha | kanda | sara
  deriving DecidableEq

inductive Verb where
  | protect | bear | weave | make | cut
  deriving DecidableEq

def Noun.name : Noun → String
  | .go => "go" | .tanti => "tanti" | .yava => "yava" | .vatsa => "vatsa"
  | .chatra => "chatra" | .tunira => "tūṇīra" | .tantu => "tantu" | .vala => "vāla"
  | .kumbha => "kumbha" | .ratha => "ratha" | .kanda => "kāṇḍa" | .sara => "śara"

def Noun.slp : Noun → String
  | .chatra => "Catra" | .tunira => "tURIra" | .vala => "vAla" | .kumbha => "kumBa"
  | .ratha => "raTa" | .kanda => "kARqa" | .sara => "Sara" | n => n.name

def Verb.objects : Verb → List Noun
  | .protect => [.go,.tanti,.yava,.vatsa]
  | .bear => [.chatra,.tunira]
  | .weave => [.tantu,.vala]
  | .make => [.kumbha,.ratha]
  | .cut => [.kanda,.sara]

def Verb.key : Verb → String
  | .protect => "pāl" | .bear => "dhṛ" | .weave => "veñ" | .make => "kṛ" | .cut => "lū"

def Verb.base : Verb → AgentNouns.Base
  | .protect => .derived "pāl" "ṇic"
  | v => .root v.key

def Verb.slp : Verb → String
  | .protect => "pAla" | .bear => "DAra" | .weave => "vAya" | .make => "kAra" | .cut => "lAva"

/-- Independent morphological targets for the written reading. -/
def Verb.stem : Verb → String
  | .protect => "pāla" | .bear => "dhāra" | .weave => "vāya"
  | .make => "kāra" | .cut => "lāva"

def radical (v : Verb) : String :=
  match v with
  | .protect => "pāl"
  | .bear => (Grammar.Phonemes.slpToIAST? (String.mk (ObjectRoots.strong "Df"))).getD ""
  | .weave => B039.onset .va ++ ObjectRoots.longTail .an
  | .make => (Grammar.Phonemes.slpToIAST? (String.mk (ObjectRoots.strong "kf"))).getD ""
  | .cut => (ObjectRoots.expansion "lU").getD ""

def right (v : Verb) := (ObjectRoots.exhibit (radical v) .an).stem

theorem right_eq (v : Verb) : right v = v.stem := by cases v <;> rfl

structure Reading where
  noun : Noun
  verb : Verb
  dependent : Nat
  head : Nat
  links : List (Nat × Nat)
  finite : List Nat := []
  role : AgentNouns.Link
  meaning : AgentNouns.Meaning
  actual : ClassMarkers.Case := .second
  uses : List CompoundPitch.Employment := []
  named : Bool := false

def Ordinary (x : Reading) :=
  x.noun ∈ x.verb.objects ∧ x.role = .object ∧ x.meaning = .agent

def Domain (x : Reading) :=
  Ordinary x ∧ (x.dependent,x.head) ∈ x.links ∧ x.dependent ≠ x.head ∧
    x.dependent ∉ x.finite ∧ x.head ∉ x.finite

def frame (x : Reading) : AgentNouns.Frame :=
  {base := x.verb.base, word := x.noun.name, link := x.role, meaning := x.meaning}

def proposal (x : Reading) := AgentNouns.attach (frame x) "aṇ"

/-- For veñ the prior exception is needed against the ā-final ka rule. -/
def grant (x : Reading) :=
  x.verb.objects.contains x.noun &&
    if x.verb == .weave then KrtQualifications.exceptionalAn (proposal x)
    else KrtQualifications.objectAn (proposal x)

theorem grant_iff (x : Reading) : grant x = true ↔ Ordinary x := by
  have takes : AgentNouns.Takes (proposal x) "aṇ" :=
    ⟨_,rfl,(AgentNouns.formation_iff _ _ _).mpr rfl⟩
  by_cases e : x.verb = .weave
  · have root : (proposal x).f.base = .root "veñ" := by
      change x.verb.base = _
      rw [e]
      rfl
    simp only [grant, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, if_pos e,
      KrtQualifications.exactExceptionalAn.iff_spec, KrtQualifications.ExceptionalAn,
      root, takes, or_true, true_or, and_true]
    rfl
  · simp only [grant, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, if_neg e,
      KrtQualifications.exactObjectAn.iff_spec, KrtQualifications.ObjectAn, takes, and_true]
    rfl

def mention (x : Reading) : ClassMarkers.Environment :=
  let w : ClassMarkers.Word := ⟨x.dependent,x.noun.name,x.actual⟩
  ⟨⟨3,2,1⟩,x.head,[⟨.seventh,if grant x then [w] else []⟩],x.links,("upapada",w)⟩

-- connects: Panini.Certified.KrtQualifications | Panini.Certified.ClassMarkers | designation | The inherited locative karman designates the object of this occurrence exactly when the agent grant and directed link both hold.
theorem designation (x : Reading) :
    ClassMarkers.designate (mention x) = true ↔ Ordinary x ∧ (x.dependent,x.head) ∈ x.links := by
  have scope : Obligation.AfterHeading ⟨3,2,1⟩ := (Obligation.inScope_iff _).mp rfl
  rw [ClassMarkers.exactUpapada.iff_spec]
  by_cases h : Ordinary x <;> simp [ClassMarkers.Designate,mention,scope,grant_iff,h]

def governor (x : Reading) : Coordination.Governor :=
  ⟨⟨⟨⟨x.dependent,x.noun.name,none⟩,⟨x.head,right x.verb,none⟩,x.links⟩,x.finite⟩,
    if ClassMarkers.designate (mention x) then [(x.dependent,x.head)] else []⟩

def plan (x : Reading) := Coordination.Plan.join .tatpurusa [x.dependent,x.head]

-- connects: Panini.Certified.ClassMarkers | Panini.Certified.Coordination | formation | The object designated on the marked suffix route must be the nonfinite first member in this exact order.
theorem formation (x : Reading) (p : Coordination.Plan) :
    Coordination.regular ⟨governor x,p⟩ = true ↔ Domain x ∧ p = plan x := by
  have up : (x.dependent,x.head) ∈ (governor x).upapadaOf ↔
      Ordinary x ∧ (x.dependent,x.head) ∈ x.links := by
    simp [governor,designation]
  rw [Coordination.exactUpapada.iff_spec]
  change (Coordination.Compatible (governor x).context ∧
    (x.dependent,x.head) ∈ (governor x).upapadaOf) ∧ p = plan x ↔ _
  rw [up]
  constructor
  · rintro ⟨⟨⟨d,_,a,b⟩,g,l⟩,r⟩
    exact ⟨⟨g,l,d,a,b⟩,r⟩
  · rintro ⟨⟨g,l,d,a,b⟩,r⟩
    exact ⟨⟨⟨d,.inl l,a,b⟩,g,l⟩,r⟩

/-! ## The two accent engines see the same boundary

The suffix is recovered from the end of the successful marked proposal.
The first member can have one, two or three vowels. Every head here
has two. Compute its compound-final background from the SLP1 spellings
and cross-check that the very same number of beats is used in IAST.
-/

def suffix (x : Reading) : CompoundPitch.Suffix :=
  if grant x then
    match (proposal x).out with
    | .grant ps => if ps.getLast? == some (.krt "aṇ") then .an else .none
    | .veto _ => .none
  else .none

theorem marked (x : Reading) (d : Domain x) : suffix x = .an := by
  rw [suffix, if_pos ((grant_iff x).mpr d.1)]
  simp [proposal,AgentNouns.attach,AgentNouns.build]

def word (x : Reading) := x.noun.name ++ x.verb.stem
def code (x : Reading) := x.noun.slp ++ x.verb.slp
def count (s : String) := (B133.nuclei s.data).length
def width (x : Reading) := count x.noun.name + 2

-- connects: Panini.Whole.CompoundText | Panini.Derivation.ObjectRoots | spelling | The SLP1 compound used for the default accent decodes into exactly the two members entering transcription.
theorem spelling (x : Reading) :
    Grammar.Phonemes.slpToIAST? (code x) = some (x.noun.name ++ right x.verb) := by
  rw [right_eq]
  apply CompoundText.codes
  · cases x.noun <;> rfl
  · cases x.verb <;> rfl

theorem sizes (x : Reading) :
    count (word x) = width x ∧ B132.nuclei (code x) = width x ∧
    0 < count x.noun.name := by
  have l : B132.nuclei x.noun.slp = count x.noun.name := by cases x.noun <;> rfl
  have r : B132.nuclei x.verb.slp = 2 := by cases x.verb <;> rfl
  have h : count x.verb.stem = 2 := by cases x.verb <;> rfl
  refine ⟨?_,?_,by cases x.noun <;> decide⟩
  · change (B133.nuclei (x.noun.name ++ x.verb.stem).data).length = _
    simp only [B133.nuclei,String.data_append,List.filter_append,List.length_append]
    exact congrArg (count x.noun.name + ·) h
  · change ((x.noun.slp ++ x.verb.slp).data.filter B132.isVowel).length = _
    simp only [String.data_append,List.filter_append,List.length_append]
    exact (congrArg (· + B132.nuclei x.verb.slp) l).trans
      (congrArg (count x.noun.name + ·) r)

def dim : CompoundPitch.Beat := ⟨.low,.low⟩

def boundary (x : Reading) : CompoundPitch.Boundary :=
  {x := ⟨x.noun.name, dim, List.replicate (count x.noun.name - 1) dim⟩
   y := ⟨right x.verb, dim, [⟨.low,.high⟩]⟩
   secondAffix := suffix x, root := x.verb.key, uses := x.uses, named := x.named}

def tone : CompoundPitch.Pitch → B132.Tone
  | .high => .udatta | .low => .low | .svarita => .svarita

def contour (x : Reading) (a : CompoundPitch.Accent) :=
  (CompoundPitch.score (boundary x) a).map tone

def background (x : Reading) : AccentRemainders.Samasa :=
  ⟨⟨{base := code x},contour x .earlier⟩,.elsewhere,x.verb.slp,[]⟩

theorem contours (x : Reading) :
    contour x .initial = B132.acute 0 (width x - 1) ∧
    contour x .earlier = B132.acute (width x - 1) 0 := by
  have n := (sizes x).2.2
  have w : width x - 1 = (count x.noun.name - 1) + 2 := by unfold width; omega
  simp only [contour,CompoundPitch.score,CompoundPitch.Member.all,CompoundPitch.silence,
    boundary,List.map_append,List.map_cons,List.map_nil,List.map_replicate,
    B132.acute,B132.lows,w]
  simp [dim,tone]
  constructor
  · exact List.replicate_append_replicate (n := count x.noun.name - 1) (m := 2)
  · rw [List.replicate_succ, List.replicate_succ' (n := count x.noun.name - 1)]
    simp

-- connects: Panini.Certified.AccentRemainders | Panini.Certified.CompoundPitch | prior_ok | The prior pitches used by the special rules really are the final accent of the joined compound at the same vowel count.
theorem prior_ok (x : Reading) : AccentRemainders.compound (background x) = true := by
  rw [AccentRemainders.exactCompound.iff_spec]
  refine ⟨.inr rfl,?_,?_,?_⟩ <;>
    simp only [background,AccentBases.size,(sizes x).2.1,(contours x).2]
  all_goals
    simp only [show B132.nuclei "" = 0 by rfl, Nat.add_zero, width]
    first | omega | congr 1 <;> omega

def special (x : Reading) :=
  let q : CompoundPitch.Query := ⟨boundary x, CompoundPitch.score (boundary x) .initial⟩
  let test := fun g => CompoundPitch.applyPitch .initial false g q
  test CompoundPitch.devoted || test (CompoundPitch.withUse .an .appointed) ||
    test CompoundPitch.craft || test CompoundPitch.namedAn ||
    test (CompoundPitch.withHead ["go","tanti","yava"] "pāla")

/-- Conditions expressed only on the original reading. -/
def First (x : Reading) :=
  CompoundPitch.Employment.devoted ∈ x.uses ∨
  CompoundPitch.Employment.appointed ∈ x.uses ∨
  (CompoundPitch.Employment.artisan ∈ x.uses ∧ x.verb ≠ .make) ∨
  (x.named = true ∧ x.verb ≠ .make) ∨
  ((x.noun = .go ∨ x.noun = .tanti ∨ x.noun = .yava) ∧ x.verb = .protect)

-- connects: Panini.Certified.KrtQualifications | Panini.Certified.CompoundPitch | special_iff | An authorized object formation carries the actual aṇ marker, keeping the lexical, appointment and restricted craft or naming alternatives distinct.
theorem special_iff (x : Reading) (d : Domain x) : special x = true ↔ First x := by
  have a : x.verb.key ≠ "kṛ" ↔ x.verb ≠ .make := by cases x.verb <;> decide
  have b : right x.verb = "pāla" ↔ x.verb = .protect := by
    rw [right_eq]
    cases x.verb <;> decide
  have c : (x.noun.name = "go" ∨ x.noun.name = "tanti" ∨ x.noun.name = "yava") ↔
      (x.noun = .go ∨ x.noun = .tanti ∨ x.noun = .yava) := by cases x.noun <;> decide
  simp only [special,Bool.or_eq_true,CompoundPitch.exactDevoted.iff_spec,
    CompoundPitch.exactAppointed.iff_spec,CompoundPitch.exactArtisan.iff_spec,
    CompoundPitch.exactNamed.iff_spec,CompoundPitch.exactKeeper.iff_spec,
    CompoundPitch.Assign,CompoundPitch.Used,CompoundPitch.realizes_iff,
    and_true,boundary,marked x d,true_and,a,b,c,First,or_assoc]

/-! ## Writing the primary pitch

Index by vowel count. The specification instead exhibits the actual
split at the marked vowel and leaves the two surrounding strings intact.
-/

def writeAt : List Char → Nat → List Char
  | [], _ => []
  | c :: cs, i =>
    if B133.isVowel c then
      match i with
      | 0 => c :: '́' :: cs
      | j+1 => c :: writeAt cs j
    else c :: writeAt cs i

def Printed (s : String) (i : Nat) (w : String) :=
  ∃ l v r, s.data = l ++ v :: r ∧ B133.isVowel v = true ∧
    (B133.nuclei l).length = i ∧ w.data = l ++ v :: '́' :: r

theorem write_split (l r : List Char) (v : Char) (h : B133.isVowel v = true) :
    writeAt (l ++ v :: r) (B133.nuclei l).length = l ++ v :: '́' :: r := by
  induction l with
  | nil => simp [writeAt,B133.nuclei,h]
  | cons c cs ih =>
    unfold B133.nuclei at ih ⊢
    cases e : B133.isVowel c <;> simp [writeAt,e,ih]

theorem seat (cs : List Char) (i : Nat) (h : i < (B133.nuclei cs).length) :
    ∃ l v r, cs = l ++ v :: r ∧ B133.isVowel v = true ∧ (B133.nuclei l).length = i := by
  induction cs generalizing i with
  | nil => simp [B133.nuclei] at h
  | cons c cs ih =>
    cases e : B133.isVowel c with
    | false =>
      have k : i < (B133.nuclei cs).length := by simpa [B133.nuclei,e] using h
      obtain ⟨l,v,r,q,a,b⟩ := ih i k
      exact ⟨c::l,v,r,congrArg (c :: ·) q,a,by simpa [B133.nuclei,e] using b⟩
    | true =>
      cases i with
      | zero => exact ⟨[],c,cs,rfl,e,rfl⟩
      | succ i =>
        have k : i < (B133.nuclei cs).length := by simpa [B133.nuclei,e] using h
        obtain ⟨l,v,r,q,a,b⟩ := ih i k
        exact ⟨c::l,v,r,congrArg (c :: ·) q,a,by simp [B133.nuclei,e] at b ⊢; exact b⟩

def printPitch (x : Reading) (p : B132.Pattern) :=
  String.mk (writeAt (x.noun.name ++ right x.verb).data (p.idxOf .udatta))

theorem print_iff (x : Reading) (p : B132.Pattern) (w : String)
    (h : p.idxOf .udatta < width x) :
    w = printPitch x p ↔ Printed (word x) (p.idxOf .udatta) w := by
  rw [printPitch,right_eq]
  change w = String.mk (writeAt (word x).data _) ↔ _
  constructor
  · rintro rfl
    rw [← (sizes x).1] at h
    obtain ⟨l,v,r,q,a,b⟩ := seat _ _ h
    refine ⟨l,v,r,q,a,b,?_⟩
    rw [← b,q]
    exact write_split l r v a
  · rintro ⟨l,v,r,q,a,b,z⟩
    apply String.ext
    rw [← b,q,z,write_split l r v a]

/-! ## Resolution and exactness

A supported interpretation must pass formation and the background
calculation. The special grounds converge on one initial contour.
Otherwise the certified background survives. No reapplication.
-/

def chosen (x : Reading) :=
  if special x then contour x .initial else contour x .earlier

def PatternFor (x : Reading) (p : B132.Pattern) :=
  (First x ∧ p = B132.acute 0 (width x - 1)) ∨
  (¬First x ∧ p = B132.acute (width x - 1) 0)

theorem choice_iff (x : Reading) (d : Domain x) (p : B132.Pattern) :
    p = chosen x ↔ PatternFor x p := by
  by_cases f : First x <;>
    simp [chosen,special_iff x d,f,PatternFor,(contours x).1,(contours x).2]

theorem peak (x : Reading) (p : B132.Pattern) (h : PatternFor x p) :
    p.idxOf .udatta < width x ∧ p.count .udatta = 1 ∧ p.length = count (word x) := by
  rw [(sizes x).1]
  have n : 2 ≤ width x := by unfold width; omega
  rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · have a := B132.one_peak 0 (width x - 1)
    exact ⟨by rw [a.2.1]; omega,a.2.2,a.1.trans (by omega)⟩
  · have a := B132.one_peak (width x - 1) 0
    exact ⟨by rw [a.2.1]; omega,a.2.2,a.1.trans (by omega)⟩

def run (x : Reading) : List (B132.Pattern × String) :=
  if Coordination.regular ⟨governor x,plan x⟩ && AccentRemainders.compound (background x)
  then [(chosen x,printPitch x (chosen x))] else []

def ReadingOf (x : Reading) (p : B132.Pattern) (w : String) :=
  Domain x ∧ PatternFor x p ∧ Printed (word x) (p.idxOf .udatta) w

-- connects: Panini.Certified.Coordination | Panini.Certified.CompoundPitch | run_iff | A connected agent compound yields exactly the independently specified high vowel, all other lows and a single written accent at that vowel.
theorem run_iff (x : Reading) (p : B132.Pattern) (w : String) :
    (p,w) ∈ run x ↔ ReadingOf x p w := by
  by_cases d : Domain x
  · simp only [run,Bool.and_eq_true,formation,d,prior_ok,and_self,ite_true,
      List.mem_singleton,Prod.mk.injEq,ReadingOf,true_and,← choice_iff x d]
    have h := peak x (chosen x) ((choice_iff x d _).mp rfl)
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,(print_iff _ _ _ h.1).mp rfl⟩
    · rintro ⟨rfl,t⟩
      exact ⟨rfl,(print_iff _ _ _ h.1).mpr t⟩
  · simp [run,formation,d,ReadingOf]

theorem progress (x : Reading) (d : Domain x) :
    (chosen x,printPitch x (chosen x)) ∈ run x := by
  simp [run,formation,d,prior_ok]

def grammar : Pass Reading B132.Pattern String where
  accepts := Domain
  allows := ReadingOf
  run := run
  checked := run_iff
  progress x := by
    constructor
    · exact fun d => ⟨_,_,(run_iff ..).mp (progress x d)⟩
    · rintro ⟨_,_,d,_⟩
      exact d

/-- One fixed authorization and pitch choice, then a structural recursion
on a strictly shorter list of characters at each step of transcription. -/
theorem bounded (x : Reading) : (run x).length ≤ 1 := by
  unfold run
  split <;> simp

theorem language (x : Reading) (w : String) :
    w ∈ grammar.outputs x ↔
      Domain x ∧ ((First x ∧ Printed (word x) 0 w) ∨
        (¬First x ∧ Printed (word x) (width x - 1) w)) := by
  rw [grammar.realizes]
  change (∃ p, ReadingOf x p w) ↔ _
  constructor
  · rintro ⟨_,d,(⟨f,rfl⟩|⟨f,rfl⟩),t⟩
    · rw [(B132.one_peak ..).2.1] at t
      exact ⟨d,.inl ⟨f,t⟩⟩
    · rw [(B132.one_peak ..).2.1] at t
      exact ⟨d,.inr ⟨f,t⟩⟩
  · rintro ⟨d,(⟨f,t⟩|⟨f,t⟩)⟩
    · exact ⟨_,d,.inl ⟨f,rfl⟩,by rwa [(B132.one_peak ..).2.1]⟩
    · exact ⟨_,d,.inr ⟨f,rfl⟩,by rwa [(B132.one_peak ..).2.1]⟩

def keeper : Reading :=
  {noun := .go,verb := .protect,dependent := 4,head := 9,links := [(4,9)],
   role := .object,meaning := .agent}

def calf : Reading := {keeper with noun := .vatsa}

theorem lexical_controls :
    grammar.outputs keeper = ["gópāla"] ∧
    grammar.outputs {keeper with uses := [.appointed]} = ["gópāla"] ∧
    grammar.outputs {keeper with noun := .tanti} = ["tántipāla"] ∧
    grammar.outputs {keeper with noun := .yava} = ["yávapāla"] ∧
    grammar.outputs calf = ["vatsapālá"] ∧
    grammar.outputs {calf with uses := [.appointed]} = ["vátsapāla"] ∧
    grammar.outputs {calf with uses := [.devoted]} = ["vátsapāla"] := by decide +kernel

def weaver : Reading := {keeper with noun := .tantu,verb := .weave}
def maker : Reading := {keeper with noun := .kumbha,verb := .make}

theorem occupational_controls :
    grammar.outputs {keeper with noun := .chatra,verb := .bear,uses := [.appointed]} =
      ["chátradhāra"] ∧
    grammar.outputs {keeper with noun := .kanda,verb := .cut} = ["kāṇḍalāvá"] ∧
    grammar.outputs {weaver with uses := [.artisan]} = ["tántuvāya"] ∧
    grammar.outputs {weaver with named := true} = ["tántuvāya"] ∧
    grammar.outputs {maker with uses := [.artisan]} = ["kumbhakārá"] ∧
    grammar.outputs {maker with noun := .ratha,named := true} = ["rathakārá"] := by
  decide +kernel

theorem formation_controls :
    grammar.outputs {keeper with links := [(9,4)]} = [] ∧
    grammar.outputs {keeper with head := 4,links := [(4,4)]} = [] ∧
    grammar.outputs {keeper with finite := [9]} = [] ∧
    grammar.outputs {keeper with verb := .make} = [] ∧
    grammar.outputs {keeper with role := .means} = [] ∧
    grammar.outputs {keeper with meaning := .action} = [] := by decide +kernel

end Panini.Whole.KeeperTone
