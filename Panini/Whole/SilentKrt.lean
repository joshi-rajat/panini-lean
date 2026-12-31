import Panini.Whole.ObjectsFromEvents
import Panini.Certified.RootChanges
import Panini.Whole.BodyKrt
import Panini.Whole.MakeKrt
import Panini.Whole.DutyStem
import Panini.Whole.Nominal
import Panini.Certified.ConsonantChoice
import Panini.Certified.Sibilants

/-!
# Speech restrained under a prescription and speech restrained otherwise

Kāśikā on 3.2.40 contrasts vācaṃyamaḥ with vāgyāmaḥ. Nyāsa explains
the śāstra requirement. The earlier Derivation.Khac.speech considers
the special suffix alone. Here even the ordinary act has an agent noun.
Both paraphrases have the same accusative am. Both lose that ending.
Only one receives a fresh am, protecting c from the change to k and g.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.40.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.94.htm
  Kāśikā on marker differences and obligatory blocking with equal residues.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.69.htm
  Nyāsa on am, Bālamanoramā on prior sup loss and the absence of mum.
  The heading here follows Kāśikā numbering (Nyāsa numbers it 68).
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
  Short penultimate a under ṇit. The test for lexical am reads the
  analyzed right member, independently of the order of grade and am.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.30.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.39.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.23.htm

The scene describes this very act, the restraints actually observed and
a complete list of which disciplines are prescribed by śāstra. IDs are
stable within their kind. No judgment of textual authority is inferred.
The one intended object is vāc in a finite active paraphrase. We test
the actor's foremost positive aim, allowing ties, and the technical
singular case citation. Assume the ordinary obligatory two-member
upapada compound, the first member a pada, and no independent exception.
Only unprefixed yam of restraint, the two direct agent prescriptions,
and isolated masculine nominative singular are in scope. Use unaccented
IAST and retain anusvāra in the option at 8.4.59. No alternative nasal
glide notation, other karman readings or external saṃhitā.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.54.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.46.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.59.htm
-/

namespace Panini.Whole.SilentKrt

open Certified Batch Derivation

structure Observance where
  actor : Nat
  act : Nat
  target : Nat
  discipline : Nat

structure Input where
  scene : B015.Scene
  actor : Nat
  act : Nat
  speech : Nat
  rank : Nat → Relations.Scale
  observances : List Observance
  scriptural : List Nat
  marks : List CaseAssignment.Expression := []
  noun : String := "vāc"
  root : String := "yam"
  prep : List String := []
  meaning : AgentNouns.Meaning := .agent
  row : B063.Case := .acc
  citation : String := "am"

def Vow (x : Input) :=
  ∃ o ∈ x.observances, o.actor = x.actor ∧ o.act = x.act ∧
    o.target = x.speech ∧ o.discipline ∈ x.scriptural

def prescribed (x : Input) :=
  x.observances.any fun o =>
    o.actor == x.actor && o.act == x.act && o.target == x.speech &&
      x.scriptural.contains o.discipline

theorem vow_iff (x : Input) : prescribed x = true ↔ Vow x := by
  simp [prescribed,Vow,List.any_eq_true,and_assoc]

def action (x : Input) : ObjectsFromEvents.Action :=
  {scene := x.scene, target := x.speech, token := x.act, marks := x.marks,
   grounds := .effects .other x.actor x.rank [] []}

def Argument (x : Input) :=
  x.actor ≠ x.speech ∧ x.speech ∈ x.scene.participants ∧
  Relations.Principal x.scene x.actor ∧ 0 < x.rank x.actor x.speech ∧
  (∀ y ∈ x.scene.participants, x.rank x.actor y ≤ x.rank x.actor x.speech) ∧
  CaseAssignment.Unexpressed ⟨⟨x.act,x.speech,.object⟩,x.marks⟩ ∧
  x.row = .acc ∧ x.citation = "am"

def objectOK (x : Input) :=
  x.actor != x.speech && ObjectsFromEvents.offered (action x) &&
    CaseAssignment.assign [.object] .acc
      ⟨(ObjectsFromEvents.act (action x)).arg,.sg,x.row,x.citation⟩

-- connects: Panini.Whole.ObjectsFromEvents | Panini.Certified.CaseAssignment | object_iff | The speech referent ranked by this actor supplies the very object slot whose earlier expressions and accusative singular are checked.
theorem object_iff (x : Input) : objectOK x = true ↔ Argument x := by
  rw [objectOK,Bool.and_eq_true,Bool.and_eq_true,ObjectsFromEvents.offered_iff,
    CaseAssignment.exactObject.iff_spec]
  simp [ObjectsFromEvents.Supported,ObjectsFromEvents.Mimics,ObjectsFromEvents.act,
    action,CaseAssignment.objectSpec,CaseAssignment.Reads,B063.readSupIff,
    show B063.sup .acc .sg = "am" from rfl,Argument,and_assoc,eq_comm (a := "am")]

def frame (x : Input) : AgentNouns.Frame :=
  {base := .root x.root, word := x.noun, meaning := x.meaning, prep := x.prep,
   link := if objectOK x then .object else .absent,
   traits := if prescribed x then [.prescribedVow] else []}

def Domain (x : Input) :=
  x.noun = "vāc" ∧ x.root = "yam" ∧ x.prep = [] ∧ Argument x ∧ x.meaning = .agent

/-- Restrict the general rule to the lexical family being compared. -/
def ordinary (x : Input) :=
  x.noun == "vāc" && x.root == "yam" && x.prep.isEmpty &&
    KrtQualifications.objectAn (AgentNouns.attach (frame x) "aṇ")

def exception (x : Input) := AgentNouns.silence (AgentNouns.attach (frame x) "khac")

theorem ordinary_iff (x : Input) : ordinary x = true ↔ Domain x := by
  simp only [ordinary,Bool.and_eq_true,KrtQualifications.exactObjectAn.iff_spec,KrtQualifications.ObjectAn,
    MakeKrt.takes,and_true]
  simp [AgentNouns.attach,frame,object_iff,Domain,and_assoc]

-- connects: Panini.Whole.ObjectsFromEvents | Panini.Certified.AgentNouns | overlap | The exceptional grant requires the same intended object plus a prescribed observance of this particular restraint.
theorem overlap (x : Input) : exception x = true ↔ Domain x ∧ Vow x := by
  simp only [exception,AgentNouns.exactSilence.iff_spec,AgentNouns.SilenceSpec,
    MakeKrt.takes,and_true]
  have feature : AgentNouns.Feature.prescribedVow ∈ (frame x).traits ↔ Vow x := by
    by_cases h : Vow x <;> simp [frame,vow_iff,h]
  rw [show (AgentNouns.attach (frame x) "khac").f = frame x from rfl,feature]
  simp [AgentNouns.Object,AgentNouns.Plain,frame,object_iff,Domain,and_assoc,
    and_comm,and_left_comm]

inductive Ending where | khac | an
  deriving DecidableEq

def log : Ending → Markers.Log
  | .khac => BodyKrt.logOf .khac
  | .an => MakeKrt.log .an

def audible (a : Ending) := Markers.spell (Markers.audible (log a))
def citation (a : Ending) := Markers.spell (Markers.source (log a))
def blocks (a : Ending) := (log a).map (DutyStem.block ∘ Markers.Event.piece)

theorem shared (a : Ending) : audible a = "a" := by
  cases a
  · exact (BodyKrt.parsed .khac).2.2.2.2.2
  · exact (MakeKrt.history .an).2.1

section
open AffixCompetition

def common : List Fact := [.sense "agent",.construction "object upapada"]
def narrower : List Fact :=
  common ++ [.rootClass "yam",.construction "unprefixed",.feature "object" "vāc",
    .sense "prescribed restraint"]

def rule (a : Ending) : Prescription :=
  let n := if a = .khac then 40 else 1
  ⟨⟨⟨citation a,⟨3,2,n⟩,false⟩,blocks a,.direct⟩,[if a = .khac then narrower else common]⟩

/-- Used only when both tests on the same frame have succeeded. -/
def joint : Site := ⟨[.nominal "vāc"],.verbal "yam",narrower⟩
def contest (a : Ending) : Contest :=
  ⟨.localRule,joint,rule .khac,rule .an,adjoin joint (rule a).suffix⟩

theorem compulsory (a : Ending) : resolve (contest a) = true ↔ a = .khac := by
  have h : Conflict joint (rule .khac) (rule .an) := (conflict_iff ..).mp rfl
  have stop : ¬ Freedom .localRule (rule .khac).suffix (rule .an).suffix := by
    intro f
    exact f.1 ⟨[B008.oral .a],(retained_iff ..).mp rfl,(retained_iff ..).mp rfl⟩
  unfold contest
  rw [generalOrSpecific _ _ _ _ _ h]
  simp only [stop,false_and,or_false,bears_iff]
  cases a <;> decide

end

def proposals (x : Input) : List Ending :=
  if ordinary x then
    if exception x then [.khac,.an].filter fun a => AffixCompetition.resolve (contest a)
    else [.an]
  else []

-- connects: Panini.Certified.KrtQualifications | Panini.Certified.AffixCompetition | priority | The general aṇ grant survives precisely when the competing equal-residue khac is unavailable.
-- connects: Panini.Certified.AgentNouns | Panini.Certified.AffixCompetition | priority | Matching the discipline to this observed act makes the narrower grant compulsory.
theorem priority (x : Input) (h : Domain x) :
    proposals x = [if prescribed x then .khac else .an] := by
  rw [proposals,if_pos ((ordinary_iff x).mpr h)]
  have only : AffixCompetition.resolve (contest .an) = false :=
    Bool.eq_false_iff.mpr (mt (compulsory .an).mp (by decide))
  have matched : exception x = prescribed x :=
    Bool.eq_iff_iff.mpr (by rw [overlap,vow_iff,and_iff_right h])
  rw [matched]
  split <;> simp [only,(compulsory .khac).mpr rfl]

/-! Record the common deletion before applying either junction. -/

def internal (x : Input) : RootChanges.Internal :=
  ⟨if x.row = .acc then .sup .second .sg else .other,.pratipadika,.luk⟩

def bare (x : Input) :=
  if RootChanges.internalLuk (internal x) then x.noun else x.noun ++ x.citation

theorem loss (x : Input) (d : Domain x) : bare x = "vāc" := by
  have row : x.row = .acc := d.2.2.2.1.2.2.2.2.2.2.1
  have luk : RootChanges.internalLuk (internal x) = true :=
    (RootChanges.exactInternal.iff_spec _).mpr
      ⟨.inr rfl,⟨.second,.sg,by simp [internal,row]⟩,rfl⟩
  rw [bare,if_pos luk,d.1]

def hasN : Ending → Bool
  | .an => (MakeKrt.erased .an).contains 'ṇ'
  | .khac => (BodyKrt.lost .khac).contains "ṇ"

def penult (a : Ending) : VerbAlternation.Site :=
  {left := ['y'],trial := 'a',right := ['m'],out := "yAm".toList,
   a := {cls := .ardha,text := (audible a).toList,marks := if hasN a then [.nn] else []}}

def right (a : Ending) :=
  let s := penult a
  let stem := if VerbAlternation.penultRun s then s.out else s.left ++ [s.trial] ++ s.right
  String.mk (stem.map fun c => if c = 'A' then 'ā' else c) ++ audible a

-- connects: Panini.Whole.MakeKrt | Panini.Certified.VerbAlternation | grade | Only aṇ retains evidence for penultimate vṛddhi after both suffixes become a.
-- connects: Panini.Whole.BodyKrt | Panini.Certified.VerbAlternation | grade | The kh and c deleted from khac leave the short vowel of yam intact.
theorem grade (a : Ending) : right a = if a = .an then "yāma" else "yama" := by
  have marked : hasN a = true ↔ a = .an := by
    cases a <;> simp [hasN,(BodyKrt.parsed .khac).2.2.2.2.1,(MakeKrt.history .an).2.2.1]
  have change : VerbAlternation.penultRun (penult a) = true ↔ a = .an := by
    rw [VerbAlternation.exactPenult.iff_spec]
    simp only [VerbAlternation.Penult,VerbAlternation.Marked,penult,marked]
    cases a <;> simp
  simp only [right,change,shared]
  split <;> rfl

def addition (x : Input) (a : Ending) : WordJoins.Query :=
  ⟨{left := bare x,right := right a,affixOfRight := citation a,vow := prescribed x},
    bare x ++ "am"⟩

def left (x : Input) (a : Ending) :=
  if WordJoins.twoAm (addition x a) then (addition x a).out else bare x

-- connects: Panini.Certified.RootChanges | Panini.Certified.WordJoins | replacement | The first am has undergone luk before a fresh exceptional am can hide the final c.
-- connects: Panini.Certified.VerbAlternation | Panini.Certified.WordJoins | replacement | The licensed yama and its actual marked suffix supply the right member needed for lexical am.
theorem replacement (x : Input) (d : Domain x) (a : Ending) :
    left x a = if a = .khac ∧ prescribed x then "vācam" else "vāc" := by
  have ins : WordJoins.twoAm (addition x a) = true ↔ a = .khac ∧ prescribed x := by
    rw [WordJoins.exactLexicalAm.iff_spec]
    have k : citation .khac = "khac" := rfl
    have n : citation .an = "aṇ" := rfl
    cases a <;> simp [WordJoins.TwoAm,WordJoins.Inside,addition,loss x d,grade,
      vow_iff,k,n,show "vāc" ++ "am" = "vācam" from rfl]
  simp only [left,ins,loss x d]
  split
  · change bare x ++ "am" = _
    rw [loss x d]
    rfl
  · rfl

def cuSite : ConsonantChoice.Contact := {x := .c,right := [.y],out := .k}
def voiceSite : ConsonantChoice.Contact := {cuSite with x := cuSite.out,out := .g}
def nasalSite := Sibilants.propose (Sibilants.lit .m) (Sibilants.lit .y) .anusvara

/-- Record the left member after 8.2.30 and after the remaining junction
rules. Read the actual exposed edge, never the suffix name. -/
def contact (l r : String) : Option (String × String) :=
  let p := String.mk l.toList.dropLast
  if r.toList.head? == some 'y' then
    match l.toList.getLast? with
    | some 'c' =>
      if ConsonantChoice.cu cuSite && ConsonantChoice.finalVoiced voiceSite then
        some (p ++ Integration.Nasal.iast (.listed cuSite.out),
              p ++ Integration.Nasal.iast (.listed voiceSite.out))
      else none
    | some 'm' => if Sibilants.finalM nasalSite then some (l,p ++ "ṃ") else none
    | _ => none
  else none

theorem exposed : contact "vāc" "yāma" = some ("vāk","vāg") := by
  have k := (ConsonantChoice.exactCu.iff_spec cuSite).mpr
    ⟨.inl rfl,(ConsonantChoice.velarize_iff ..).mp rfl⟩
  have g := (ConsonantChoice.exactFinalVoiced.iff_spec voiceSite).mpr
    ⟨rfl,(ConsonantChoice.voice_iff ..).mp rfl⟩
  simp only [contact,k,g]
  rfl

theorem protected_edge : contact "vācam" "yama" = some ("vācam","vācaṃ") := by
  have n := (Sibilants.exactFinalM.iff_spec nasalSite).mpr
    ⟨rfl,rfl,rfl,⟨.y,rfl,by decide⟩,rfl⟩
  simp only [contact,n]
  rfl

structure Trace where
  affix : Ending
  internalSup : String
  afterLoss : String
  leftBeforeContact : String
  head : String
  afterCu : String
  finalLeft : String
  deriving DecidableEq

def request (stem : String) : Nominal.Request := ⟨stem,.masc,.nom,1⟩

def assemble (x : Input) (a : Ending) : Option (Trace × Nominal.Request) :=
  let l := left x a
  let r := right a
  (contact l r).map fun e =>
    (⟨a,x.citation,bare x,l,r,e.1,e.2⟩,request (e.2 ++ r))

def prepare (x : Input) := (proposals x).filterMap (assemble x)

def vowed : Trace := ⟨.khac,"am","vāc","vācam","yama","vācam","vācaṃ"⟩
def simple : Trace := ⟨.an,"am","vāc","vāc","yāma","vāk","vāg"⟩

def Issued (x : Input) (t : Trace) (q : Nominal.Request) :=
  Domain x ∧ ((Vow x ∧ t = vowed ∧ q = request "vācaṃyama") ∨
    (¬ Vow x ∧ t = simple ∧ q = request "vāgyāma"))

theorem ready (x : Input) (d : Domain x) :
    prepare x = if prescribed x then [(vowed,request "vācaṃyama")]
      else [(simple,request "vāgyāma")] := by
  have c : x.citation = "am" := d.2.2.2.1.2.2.2.2.2.2.2
  rw [prepare,priority x d]
  by_cases h : Vow x
  · simp only [vow_iff,h,if_true,List.filterMap_cons,assemble,replacement x d,
      and_self,grade,reduceCtorEq,if_false,loss x d,c,protected_edge]
    rfl
  · simp only [vow_iff,h,if_false,List.filterMap_cons,assemble,replacement x d,
      and_false,grade,loss x d,c,exposed]
    rfl

theorem rejected (x : Input) (h : ¬ Domain x) : prepare x = [] := by
  simp [prepare,proposals,ordinary_iff,h]

-- connects: Panini.Certified.WordJoins | Panini.Certified.ConsonantChoice | issued_iff | Absence of lexical am exposes c for both the change to k and voicing of that k before y.
-- connects: Panini.Certified.WordJoins | Panini.Certified.Sibilants | issued_iff | A fresh am on the same case-stripped member makes final m the segment in contact with y.
theorem issued_iff (x : Input) (t : Trace) (q : Nominal.Request) :
    (t,q) ∈ prepare x ↔ Issued x t q := by
  by_cases d : Domain x
  · by_cases v : Vow x <;> simp [ready x d,vow_iff,Issued,d,v]
  · simp [rejected x d,Issued,d]

def compounds : Pass Input Trace Nominal.Request where
  accepts := Domain
  allows := Issued
  run := prepare
  checked := issued_iff
  progress x := by
    refine ⟨fun d => ?_,fun ⟨_,_,h⟩ => h.1⟩
    by_cases v : Vow x
    · exact ⟨_,_,d,.inl ⟨v,rfl,rfl⟩⟩
    · exact ⟨_,_,d,.inr ⟨v,rfl,rfl⟩⟩

theorem feeds : compounds.Feeds (Nominal.grammar false) := by
  rintro x t q ⟨_,⟨_,_,rfl⟩|⟨_,_,rfl⟩⟩
  · exact ⟨⟨"vācaṃyam",(Nominal.parse_iff ..).mp (by decide)⟩,by decide⟩
  · exact ⟨⟨"vāgyām",(Nominal.parse_iff ..).mp (by decide)⟩,by decide⟩

def grammar := compounds.chain (Nominal.grammar false) feeds

theorem path_iff (x : Input) (t : Trace) (q : Nominal.Request) (h : Nominal.History)
    (w : String) :
    ((t,q,h),w) ∈ grammar.run x ↔ Issued x t q ∧ Nominal.Licenses q h w :=
  grammar.checked x (t,q,h) w

theorem continues {x t q} (h : (t,q) ∈ prepare x) :
    ∃ p w, ((t,q,p),w) ∈ grammar.run x := compounds.continues _ feeds h

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

theorem words (x : Input) (d : Domain x) :
    grammar.outputs x = if prescribed x then ["vācaṃyamaḥ"] else ["vāgyāmaḥ"] := by
  rw [grammar,Pass.outputs_chain]
  change ((prepare x).map Prod.snd).flatMap _ = _
  rw [ready x d]
  split <;> rw [List.map_singleton,List.flatMap_singleton,Nominal.agreement] <;> rfl

theorem empty (x : Input) (h : ¬ Domain x) : grammar.outputs x = [] := by
  rw [grammar,Pass.outputs_chain]
  change ((prepare x).map Prod.snd).flatMap _ = _
  rw [rejected x h]
  rfl

/-- Independent of case assignment, affix lookup, marker parsing and the
nominal generator. The two observed words recover opposite readings. -/
def Reading (x : Input) (w : String) :=
  Domain x ∧ ((Vow x ∧ w = "vācaṃyamaḥ") ∨ (¬ Vow x ∧ w = "vāgyāmaḥ"))

-- connects: Panini.Certified.AgentNouns | Panini.Whole.Nominal | sound_complete | The prescribed restraint alone permits the short-vowel head, carried with its own contact through masculine singular inflection at pause.
theorem sound_complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Reading x w := by
  by_cases d : Domain x
  · by_cases v : Vow x <;> simp [words x d,vow_iff,Reading,d,v]
  · simp [empty x d,Reading,d]

/-- The input scans are structural. The single competition has two
probes and at most one survivor, with one contact and one outer cell. -/
theorem bounded (x : Input) : (grammar.run x).length ≤ 1 := by
  rw [← List.length_map (f := Prod.snd),← Pass.outputs]
  by_cases d : Domain x
  · rw [words x d]
    split <;> decide
  · rw [empty x d]
    decide

def restraint : Input :=
  {scene := {participants := [1,2,3],controls := [(1,2),(1,3)]},
   actor := 1,act := 7,speech := 2,rank := fun _ y => if y = 2 then 2 else 1,
   observances := [⟨1,7,2,4⟩],scriptural := [4]}

def voluntary := {restraint with scriptural := [5]}

theorem witness :
    ordinary restraint = true ∧ exception restraint = true ∧
    prepare restraint = [(vowed,request "vācaṃyama")] ∧
    prepare voluntary = [(simple,request "vāgyāma")] ∧
    grammar.outputs restraint = ["vācaṃyamaḥ"] ∧
    grammar.outputs voluntary = ["vāgyāmaḥ"] := by
  have a := (ordinary_iff restraint).mp (by decide)
  have b := (ordinary_iff voluntary).mp (by decide)
  rw [ready _ a,ready _ b,words _ a,words _ b]
  decide

theorem controls :
    grammar.outputs {restraint with observances := [⟨1,8,2,4⟩]} = ["vāgyāmaḥ"] ∧
    grammar.outputs {restraint with rank := fun _ y => y} = [] ∧
    grammar.outputs {restraint with marks := [⟨⟨7,2,.object⟩,some .ting⟩]} = [] ∧
    grammar.outputs {restraint with citation := "ṅas"} = [] ∧
    grammar.outputs {restraint with prep := ["sam"]} = [] ∧
    "vācaṃyāmaḥ" ∉ grammar.outputs restraint ∧
    "vāgyamaḥ" ∉ grammar.outputs voluntary := by
  have a := (ordinary_iff restraint).mp (by decide)
  have b := (ordinary_iff voluntary).mp (by decide)
  rw [words _ a,words _ b]
  decide +kernel

end Panini.Whole.SilentKrt
