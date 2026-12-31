import Panini.Certified.VelarClass
import Panini.Whole.FinalLoss
import Panini.Whole.CallLength

/-!
# Which way was it? The exception for upari svid āsīt

Kāśikā on 8.2.97 takes vicāra to be examination by evidence. On
8.2.102 it contrasts adhaḥ svid āsī3t (high) and upari svid āsī3t
(low). Nyāsa explicitly calls the latter an exception. This is the
deliberation reading, separate from the questions of 8.2.100/105,
the expectant commands of CallLength and the replies of ReplyLength.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.97.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.102.htm

Take the unextended Vedic as 'be' with a supplied third singular laṅ
analysis, body ās- after āṭ and coalescence, t already exposed. The
Kāśikā and Nyāsa on 7.3.96–97 give āsīt and the contrasting āḥ, the
latter in the salila passage. The t of the unaugmented ending is lost
under 6.1.68 in the project numbering. Final s follows the ordinary
ru and visarga path. We use the normalized, isolated spelling of each
pada and choose the voiceless t spelling. The word key for 8.2.102
is tested on the result. The nucleus scan uses the spelling before
pausal visarga, which does not alter the vowels.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.96.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.97.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm

Only the two cited āsīt clauses are attested here. An āḥ clause is
a conditional prediction for a hypothetical independent witness. No
such recitation is asserted. Input reports are normalized SLP1 with
the protraction removed, aligned by passage and analysis. As in
VelarClass we trust the analysis and compare vocalism only. Supplied
evidence links identify the hypotheses under examination. Contours
are incoming tones, one per vowel. We compute positive prescriptions,
excluding optional abandonment of all protraction, other utterance
types, variant analyses, external sandhi and other final stop choices.
-/

namespace Panini.Whole.EndQuestion
open Batch Certified
open WordEndings (Tone Nucleus Vocalic Line Timed changeLast changeLast_iff Last)
open VelarClass (Citation Key Witness)

inductive Side where | below | above
  deriving DecidableEq

inductive Ending where | extended | bare
  deriving DecidableEq

structure Input where
  vedic : Bool
  passage : String
  issue : Nat
  side : Side
  examined : List (Nat × Side)
  sources : List Citation
  tones : B183.Contour

def opening : Side → String
  | .above => "upari"
  | .below => "adhaḥ"

def slpHead : Side → String
  | .above => "upari"
  | .below => "aDaH"

def key (q : Input) : Key :=
  ⟨⟨q.passage,2,"laṅ tip"⟩,"as",.unextended,['t']⟩

def inScope (q : Input) (c : Citation) :=
  c.words.length == 3 && c.words.take 2 == [slpHead q.side,"svid"]

def vowels : Ending → List Char
  | .extended => ['A','I']
  | .bare => ['A']

def Supported (q : Input) (e : Ending) :=
  ∃ c ∈ q.sources, c.words.length = 3 ∧ c.words.take 2 = [slpHead q.side,"svid"] ∧
    c.key = key q ∧ ∃ w, c.words[2]? = some w ∧ VelarClass.nuclei w.toList = vowels e

def residue : Ending → List Char
  | .extended => ['I','t']
  | .bare => ['t']

def tip : VerbAlternation.Suffix :=
  {cls := .sarva, text := ['t'], marks := [.p], tin := true}

def trial (q : Input) (e : Ending) : VelarClass.Augment :=
  ⟨{word := "as", a := tip, out := residue e, vedic := q.vedic},
    (key q).address,['A','s'],q.sources.filter (inScope q)⟩

theorem evidence (q : Input) (e : Ending) :
    Witness .vocalism (q.sources.filter (inScope q)) (key q) (vowels e) ↔
      Supported q e := by
  simp [Witness,Supported,inScope,VelarClass.view,key,and_assoc]

theorem available (q : Input) (e : Ending) :
    VelarClass.endingRun (trial q e) = true ↔ q.vedic = true ∧ Supported q e := by
  have single : VerbAlternation.Single tip :=
    (VerbAlternation.single_iff tip).mp (by decide)
  have k : (trial q e).key = key q := rfl
  rw [VelarClass.exactVedicEnding.iff_spec,VelarClass.VedicEnding,k,← evidence]
  cases e <;>
    simp [trial,VerbAlternation.Adds,single,residue,
      show tip.text = ['t'] from rfl,vowels,
      show VelarClass.nuclei ['A','s'] = ['A'] from rfl]

/-- Convert the two effective residues to the phone inventory of 6.1.68. -/
def loss (e : Ending) : LexicalChanges.LossSite :=
  let last : B126.Phone := .p .s
  let body : B126.Form := [.aa,last]
  match residue e with
  | ['I','t'] => ⟨[.aa],last,.neither,.ti,false,.ii,[.p .t],body⟩
  | _ => ⟨[.aa],last,.neither,.ti,false,.p .t,[],body⟩

def beforePause (e : Ending) :=
  let x := loss e
  FinalLoss.text (if LexicalChanges.loss68 x then x.out
                  else x.left ++ [x.last,x.first] ++ x.rest)

def isolated : Ending → String
  | .extended => "āsīt"
  | .bare => "āḥ"

theorem lost_iff (e : Ending) : LexicalChanges.loss68 (loss e) = true ↔ e = .bare := by
  rw [LexicalChanges.exactEnding.iff_spec]
  cases e <;> simp [loss,residue,LexicalChanges.EndingLoss,B126.Phone.hal]
  decide

theorem visible (e : Ending) :
    beforePause e = (if e = .bare then "ās" else "āsīt") := by
  unfold beforePause
  simp only [lost_iff]
  cases e <;> rfl

theorem paused (e : Ending) : FinalLoss.pause (beforePause e) = isolated e := by
  rw [visible,eq_comm,← FinalLoss.pause_iff]
  cases e with
  | extended => exact .inl ⟨by decide,rfl⟩
  | bare =>
    obtain ⟨a,b⟩ := Pause.ordinary ['ā']
    exact .inr ⟨rfl,(['ā'],.ru),(Pause.exactRu.iff_spec _).mp a,
      (Pause.exactVisarga.iff_spec _).mp b⟩

-- connects: Panini.Certified.VelarClass | Panini.Certified.LexicalChanges | protects | The extra vowel licensed for this occurrence keeps t from being the lone consonant after s.
theorem protects (q : Input) (e : Ending) :
    (VelarClass.endingRun (trial q e) = true ∧ LexicalChanges.loss68 (loss e) = false) ↔
      q.vedic = true ∧ Supported q .extended ∧ e = .extended := by
  rw [available,← Bool.not_eq_true,lost_iff]
  cases e <;> simp

/-- Independent nucleus description. The īṭ branch alone adds a nucleus
after the ā of ās-. The particle svid contributes the preceding i. -/
def onset : Side → List Vocalic
  | .above => [.u,.a,.i,.i]
  | .below => [.a,.a,.i]

def prior (q : Input) (e : Ending) :=
  onset q.side ++ if e = .extended then [Vocalic.aa] else []

def finalV : Ending → Vocalic
  | .extended => .ii
  | .bare => .aa

def Fits (q : Input) (e : Ending) := q.tones.length = (prior q e).length + 1

def Inspected (q : Input) := (q.issue,q.side) ∈ q.examined

def pitch : Side → Ending → Tone
  | .above,.extended => .low
  | _,_ => .high

def words (q : Input) (e : Ending) := [opening q.side,"svid",isolated e]

def sound (q : Input) (e : Ending) (t : Tone) : Line :=
  List.zipWith CallLength.untimed (prior q e) q.tones ++ [⟨finalV e,t,true⟩]

abbrev Output := List String × Line

def Allowed (q : Input) (e : Ending) (o : Output) :=
  q.vedic = true ∧ Supported q e ∧ Inspected q ∧ Fits q e ∧
    o = (words q e,sound q e (pitch q.side e))

def Domain (q : Input) :=
  q.vedic = true ∧ Inspected q ∧ ∃ e, Supported q e ∧ Fits q e

def scan (q : Input) (e : Ending) :=
  (CallLength.nuclei (beforePause e)).map (onset q.side ++ ·)

theorem scanned (q : Input) (e : Ending) :
    scan q e = some (prior q e ++ [finalV e]) := by
  rw [scan,visible]
  cases e <;> cases h : q.side <;> simp only [prior,h] <;> rfl

/-- Before asking about the lexical exception, the high proposal must
apply to this proposition. The exception tests a separate low proposal
on the same original input, never the already prolonged result. -/
def examine (q : Input) (x y : Line) :=
  WordEndings.examine ⟨q.vedic,q.examined.contains (q.issue,q.side),[],⟨x,y⟩⟩

def exceptional (ws : List String) (x y : Line) :=
  WordEndings.above ⟨ws,[("svid",.other)],⟨x,y⟩⟩

def intone (q : Input) (e : Ending) : Option Output := do
  let vs ← scan q e
  if q.tones.length = vs.length then
    let xs := List.zipWith CallLength.untimed vs q.tones
    let high ← changeLast .high xs
    if examine q xs high then
      let low ← changeLast .low xs
      let ws := [opening q.side,"svid",FinalLoss.pause (beforePause e)]
      return (ws,if exceptional ws xs low then low else high)
    else none
  else none

def original (q : Input) (e : Ending) :=
  List.zipWith CallLength.untimed (prior q e ++ [finalV e]) q.tones

theorem change (q : Input) (e : Ending) (h : Fits q e) (t : Tone) :
    Last ⟨original q e,sound q e t⟩ t := by
  obtain ⟨u,j⟩ := CallLength.terminal (prior q e) (finalV e) q.tones h
  exact ⟨_,CallLength.untimed _ u,j,rfl⟩

theorem default_iff (q : Input) (e : Ending) (h : Fits q e) :
    examine q (original q e) (sound q e .high) = true ↔
      q.vedic = true ∧ Inspected q := by
  simp only [examine,WordEndings.exactExamine.iff_spec,WordEndings.ExamineSpec,
    change q e h,List.contains_iff_mem,Inspected,and_true]

theorem veto_iff (q : Input) (e : Ending) (h : Fits q e) :
    exceptional (words q e) (original q e) (sound q e .low) = true ↔
      q.side = .above ∧ e = .extended := by
  simp only [exceptional,WordEndings.exactAbove.iff_spec,WordEndings.AboveSpec,
    change q e h,and_true,words]
  cases q.side <;> cases e <;> decide

theorem intone_iff (q : Input) (e : Ending) (o : Output) :
    intone q e = some o ↔
      q.vedic = true ∧ Inspected q ∧ Fits q e ∧ o = (words q e,sound q e (pitch q.side e)) := by
  unfold intone
  rw [scanned]
  simp only [Option.bind_eq_bind,Option.some_bind,List.length_append,List.length_singleton]
  by_cases h : Fits q e
  · have high := (changeLast_iff _ _).mpr (change q e h .high)
    have low := (changeLast_iff _ _).mpr (change q e h .low)
    rw [if_pos (show q.tones.length = (prior q e).length + 1 from h)]
    change ((changeLast .high (original q e)).bind _) = _ ↔ _
    dsimp only at high low
    rw [high,Option.some_bind,← original]
    by_cases good : q.vedic = true ∧ Inspected q
    · rw [if_pos ((default_iff q e h).mpr good),low,Option.some_bind,paused]
      change some (words q e, if exceptional (words q e) (original q e) (sound q e .low)
        then sound q e .low else sound q e .high) = _ ↔ _
      simp only [veto_iff q e h,good.1,good.2,h,true_and,Option.some.injEq]
      cases q.side <;> cases e <;> simp [pitch,eq_comm]
    · rw [if_neg (mt (default_iff q e h).mp good)]
      exact iff_of_false (by simp) (fun p => good ⟨p.1,p.2.1⟩)
  · simp [Fits] at h
    simp [Fits,h]

def run (q : Input) : List (Ending × Output) :=
  ([Ending.extended,.bare].filter fun e => VelarClass.endingRun (trial q e)).filterMap
    fun e => (intone q e).map (e,·)

-- connects: Panini.Certified.VelarClass | Panini.Certified.WordEndings | sound_complete | Use the citation-supported ending to test the complete lexical exception against the otherwise high Vedic deliberation.
-- connects: Panini.Whole.CallLength | Panini.Whole.FinalLoss | sound_complete | Scan the surviving verb and align its last vowel to the normalized isolated word used for the lexical test.
theorem sound_complete (q : Input) (e : Ending) (o : Output) :
    (e,o) ∈ run q ↔ Allowed q e o := by
  have all (d : Ending) : d ∈ [Ending.extended,.bare] := by cases d <;> simp
  simp only [run,List.mem_filterMap,List.mem_filter,all,true_and,available,
    Option.map_eq_some',Prod.mk.injEq,intone_iff,Allowed]
  constructor
  · rintro ⟨_,⟨v,s⟩,_,⟨_,i,f,w⟩,rfl,rfl⟩
    exact ⟨v,s,i,f,w⟩
  · rintro ⟨v,s,i,f,w⟩
    exact ⟨e,⟨v,s⟩,o,⟨v,i,f,w⟩,rfl,rfl⟩

theorem progress (q : Input) : Domain q ↔ ∃ e o, Allowed q e o := by
  constructor
  · rintro ⟨v,i,e,s,f⟩
    exact ⟨e,_,v,s,i,f,rfl⟩
  · rintro ⟨e,_,v,s,i,f,_⟩
    exact ⟨v,i,e,s,f⟩

def grammar : Pass Input Ending Output := ⟨Domain,Allowed,run,sound_complete,progress⟩

theorem continues (q : Input) (e : Ending) (a : VelarClass.endingRun (trial q e) = true)
    (i : Inspected q) (h : Fits q e) :
    ∃ o, (e,o) ∈ run q := by
  obtain ⟨v,s⟩ := (available q e).mp a
  exact ⟨_,(sound_complete ..).mpr ⟨v,s,i,h,rfl⟩⟩

/-- Finite scans of the evidence and contour and exactly two candidate
residues. Even if both are supported, their vowel counts differ. -/
theorem bounded (q : Input) : (run q).length ≤ 1 := by
  have impossible (a b : Output) (u : intone q .extended = some a)
      (v : intone q .bare = some b) : False := by
    have f := ((intone_iff ..).mp u).2.2.1
    have g := ((intone_iff ..).mp v).2.2.1
    simp [Fits,prior] at f g
    omega
  cases u : intone q .extended <;> cases v : intone q .bare
  all_goals first
    | exact False.elim (impossible _ _ u v)
    | cases a : VelarClass.endingRun (trial q .extended) <;>
      cases b : VelarClass.endingRun (trial q .bare) <;> simp [run,a,b,u,v]

/-- Low pitch identifies both the spatial alternative and the supported
augmented reading. A bare t would have disappeared before this scan. -/
-- connects: Panini.Certified.WordEndings | Panini.Whole.PlutaDuration | duration | Exactly one prolonged nucleus survives with a low three-mora ī precisely for the complete upari formula.
theorem duration {q : Input} {e : Ending} {o : Output} (m : (e,o) ∈ run q) :
    Pluta.timings o.2 = [⟨pitch q.side e,[(finalV e,3)]⟩] ∧
    (Pluta.timings o.2 = [⟨.low,[(.ii,3)]⟩] ↔ q.side = .above ∧ e = .extended) ∧
    ∀ t ∈ Pluta.timings o.2, ∃ n ∈ o.2, Pluta.clock n t = true := by
  refine ⟨?_,?_,fun t g => (Pluta.located _ t).mp g⟩
  all_goals
    rw [((sound_complete ..).mp m).2.2.2.2]
    simp only [sound,Pluta.timings,List.filter_append,CallLength.unmarked,List.nil_append]
    cases q.side <;> cases e <;> decide

/-- Both local proposals have support on the same original sentence,
but the exceptional one is the only surviving contour. -/
theorem priority {q : Input} (v : q.vedic = true) (i : Inspected q)
    (s : Supported q .extended) (f : Fits q .extended) (a : q.side = .above) :
    examine q (original q .extended) (sound q .extended .high) = true ∧
    exceptional (words q .extended) (original q .extended) (sound q .extended .low) = true ∧
    (.extended,words q .extended,sound q .extended .low) ∈ run q ∧
    (.extended,words q .extended,sound q .extended .high) ∉ run q := by
  refine ⟨(default_iff _ _ f).mpr ⟨v,i⟩,(veto_iff _ _ f).mpr ⟨a,rfl⟩,?_,?_⟩
  · exact (sound_complete ..).mpr ⟨v,s,i,f,by rw [a]; rfl⟩
  · intro bad
    have h := ((sound_complete ..).mp bad).2.2.2.2
    simp [a,pitch,sound] at h

def exampleOf (s : Side) (verb : String) (count : Nat) : Input :=
  {vedic := true,passage := "deliberation",issue := 5,side := s,
   examined := [(5,.below),(5,.above)],
   sources := [⟨⟨⟨"deliberation",2,"laṅ tip"⟩,"as",.unextended,['t']⟩,
                [slpHead s,"svid",verb]⟩],
   tones := List.replicate count .anudatta}

def audible (q : Input) :=
  (grammar.outputs q).map fun o => (o.1,Pluta.timings o.2)

/-- The attested lexical contrast, with illustrative incoming contours. -/
theorem contrast :
    audible (exampleOf .below "AsIt" 5) =
      [(["adhaḥ","svid","āsīt"],[⟨.high,[(.ii,3)]⟩])] ∧
    audible (exampleOf .above "AsIt" 6) =
      [(["upari","svid","āsīt"],[⟨.low,[(.ii,3)]⟩])] := by
  exact ⟨rfl,rfl⟩

/-- Hypothetical report with āḥ. Lengthening the ī of the cited
formula here would invent an entire vowel, as well as the low pitch. -/
theorem prediction :
    audible (exampleOf .above "AH" 5) =
      [(["upari","svid","āḥ"],[⟨.high,[(.aa,3)]⟩])] := by rfl

theorem controls :
    run {exampleOf .above "AsIt" 6 with examined := [(5,.below)]} = [] ∧
    run {exampleOf .above "AsIt" 6 with issue := 6} = [] ∧
    run {exampleOf .above "AsIt" 6 with vedic := false} = [] ∧
    run {exampleOf .above "AsIt" 6 with passage := "other"} = [] ∧
    run {exampleOf .above "AsIt" 6 with sources := (exampleOf .below "AsIt" 5).sources} = [] ∧
    run (exampleOf .above "Asit" 6) = [] ∧
    run (exampleOf .above "AsIt" 5) = [] ∧
    run (exampleOf .above "AH" 6) = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.EndQuestion
