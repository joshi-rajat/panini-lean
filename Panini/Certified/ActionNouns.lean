import Panini.RuleExact

/-!
# Nominal suffixes in the ghañ, ac and ap series

The reading throughout is that of the Kāśikā, Puṣpā recension, 3.3.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
Numbers follow tools/sutras.tsv. The kārikās and the additional
proposals explicitly reported as vaktavya or upasaṃkhyāna are separate
unless specifically mentioned below.

Each question concerns one grant, prior to competition with other
grants. In particular neither an exception to an a-affix nor a positive
answer for a default settles the choice among all kṛt affixes. The
independent provisions for feminine and neuter formations, accent,
marker deletion, vowel grades, inflection and sandhi remain separate.
Alternatives prescribed by a single rule include both marked choices.
A negative answer means that the requested step is unavailable on
this ground. It cannot rule out the same result by a different route.

The input is a dhātu with its lexical identity and the actual sound
sequence at this step. Thus iṅ and iṇ can have the same sounds.
Unmarked lexical keys identify the entry or entries cited by the
commentary. Sounds use unaccented precomposed IAST. Multiple preverbs
are possible. They are given in order of attachment in the word,
outside first. The governing upasarga is the one immediately construed
with the root, last in that list. An independent noun or particle
does not count as a preverb. All preceding material is conserved.

The meaning is that of the intended derivative. For the a-affixes from
3.3.20 on we take the standing headings exactly as stated again under
3.3.56, bhāva or a nonagent kāraka in naming use. This tests the
productive rules. The occasional non-name uses licensed separately
by ca of 3.3.19 are not turned into a general licence on all roots.
We make no completeness claim for 3.3.19 itself. See Nyāsa
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.19.htm
and Kāśikā
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.56.htm .
-/
namespace Panini.Certified.ActionNouns

inductive Role where
  | agent | object | instrument | recipient | source | locus
  deriving DecidableEq

inductive Meaning where
  | action
  | participant (role : Role) (name : Bool)
  | other
  deriving DecidableEq

inductive Preverb where
  | pra | paraAway | apa | sam | anu | ava | nis | dus | vi | aa | ni
  | adhi | api | ati | su | ud | abhi | prati | pari | upa
  deriving DecidableEq

/-- These are observations about what is being expressed. Several can
coincide, for example use at a sacrifice and a particular material.
All observations are complete, so an absent feature is false. -/
inductive Feature where
  | distress | durable | count | measure | grain | sacrifice | extensive | speech
  | metre | constituent | clenchedFingers | game | diceLike | prescribed | accomplished
  | turn | skipped | nearby | theft | dwelling | piledObject | body
  | assemblingHeap | group | animate | orderedAboveBelow
  | feminine | curse | seekingGain | wildRice | rain
  | due | occurred | cord | merchant | suspendingScales | controllingTeam | wrap
  | disrespect | lute | handful | forTrade | tied | joy | animals
  | gathering | driving | dice | first | conception
  deriving DecidableEq

structure Input where
  key : String
  sounds : String
  preverbs : List Preverb := []
  meaning : Meaning := .action
  facts : List Feature := []

inductive Affix where
  | ghan | ac | ap | na | nac | inun
  deriving DecidableEq

structure Product where
  preverbs : List Preverb
  host : String
  affix : Affix
  deriving DecidableEq

structure Query where
  x : Input
  result : Product

def has (x : Input) (k : Feature) := x.facts.contains k
def nextTo (x : Input) (p : Preverb) := x.preverbs.getLast? == some p
def With (x : Input) (p : Preverb) := ∃ ps, x.preverbs = ps ++ [p]

theorem next_iff (x : Input) (p : Preverb) :
    nextTo x p = true ↔ With x p := by
  simp [nextTo, With, List.getLast?_eq_some_iff]

def nominal : Meaning → Bool
  | .action => true
  | .participant role name => name && role != .agent
  | .other => false

def Ordinary (x : Input) :=
  x.meaning = .action ∨ ∃ role, x.meaning = .participant role true ∧ role ≠ .agent

private theorem nominal_iff (x : Input) : nominal x.meaning = true ↔ Ordinary x := by
  cases h : x.meaning with
  | participant r b => cases b <;> simp [nominal,Ordinary,h]
  | _ => simp [nominal,Ordinary,h]

/-- The machine builds the proposed attachments from the input in
word order. The reference checks each field of a completed analysis. -/
def attach (x : Input) (stem : String) (choices : List Affix) : List Product :=
  choices.map fun a => ⟨x.preverbs,stem,a⟩

def applyTo (test : Input → Bool) (stem : Input → String)
    (choices : List Affix) (q : Query) :=
  test q.x && (attach q.x (stem q.x) choices).contains q.result

def Result (q : Query) (stem : String) (a : Affix) :=
  q.result.preverbs = q.x.preverbs ∧ q.result.host = stem ∧ q.result.affix = a

def Gives (q : Query) := Result q q.x.sounds

theorem apply_iff (test : Input → Bool) (stem : Input → String)
    (choices : List Affix) (q : Query) :
    applyTo test stem choices q = true ↔
      test q.x = true ∧ ∃ a ∈ choices, Result q (stem q.x) a := by
  rcases q with ⟨x,⟨ps,w,a⟩⟩
  simp [applyTo,attach,Result,eq_comm (a := ps),eq_comm (a := w),eq_comm (a := a)]

def select (test : Input → Bool) :=
  applyTo (fun x => nominal x.meaning && test x) Input.sounds

theorem one (test : Input → Bool) (a : Affix) (q : Query) :
    select test [a] q = true ↔ Ordinary q.x ∧ test q.x = true ∧ Gives q a := by
  simp [select,apply_iff,nominal_iff,Gives,and_assoc]

theorem two (test : Input → Bool) (a b : Affix) (q : Query) :
    select test [a,b] q = true ↔ Ordinary q.x ∧ test q.x = true ∧ (Gives q a ∨ Gives q b) := by
  simp [select,apply_iff,nominal_iff,Gives,and_assoc,or_and_right,exists_or]

private def propose (x : Input) (a : Affix) : Query := ⟨x,x.preverbs,x.sounds,a⟩

private def base (key : String) (ps : List Preverb := []) (facts : List Feature := []) :
    Input := {key,sounds := key,preverbs := ps,facts}

/-! ## Agents and actions

The future restriction ends before 3.3.16. We include the Kāśikā's
upatāpa qualification for spṛś. An alternative ac in another sense
is a different rule even if the eventual segmental shape is identical.
The property sthira is persistence over time, compatible with motion.
The further disease, fish and strength proposals are separate.
-/

def agency (m : Meaning) :=
  match m with
  | .participant .agent _ => true
  | _ => false

def Agent (x : Input) := ∃ b, x.meaning = .participant .agent b

private theorem agency_iff (x : Input) : agency x.meaning = true ↔ Agent x := by
  cases h : x.meaning with
  | participant r b => cases r <;> simp [agency,Agent,h]
  | _ => simp [agency,Agent,h]

def agentGrant (test : Input → Bool) :=
  applyTo (fun x => agency x.meaning && test x) Input.sounds [.ghan]

private theorem agent_iff (test : Input → Bool) (q : Query) :
    agentGrant test q = true ↔ Agent q.x ∧ test q.x = true ∧ Gives q .ghan := by
  simp [agentGrant,apply_iff,agency_iff,Gives,and_assoc]

private def actor (s : String) (facts : List Feature := []) :=
  {base s [] facts with meaning := .participant .agent false}

def four (x : Input) :=
  ["pad","ruj","viś"].contains x.key || (x.key == "spṛś" && has x .distress)

def FourAgents (q : Query) :=
  Agent q.x ∧ (q.x.key = "pad" ∨ q.x.key = "ruj" ∨ q.x.key = "viś" ∨
    (q.x.key = "spṛś" ∧ .distress ∈ q.x.facts)) ∧ Gives q .ghan

-- coverage: 3.3.16 | exactAgents | Select agent ghañ for pad, ruj, viś and spṛś in the last case restricted to distress.
-- reading: 3.3.16 | exactAgents | Kāśikā with the upatāpa qualification on spṛś and no future condition | Lexical root, agent reading, intended sense and preverbs | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactAgents : RuleExact "3.3.16" (agentGrant four) FourAgents := by
  refine ⟨?_, ⟨propose (actor "spṛś" [.distress]) .ghan, by decide⟩,
    ⟨propose (actor "spṛś") .ghan, by decide⟩⟩
  intro q
  simp [agent_iff,four,has,FourAgents,or_assoc]

def lasting (x : Input) := x.key == "sṛ" && has x .durable

def LastingAgent (q : Query) :=
  Agent q.x ∧ q.x.key = "sṛ" ∧ .durable ∈ q.x.facts ∧ Gives q .ghan

-- coverage: 3.3.17 | exactDurable | Select agent ghañ from sṛ when the agent persists over time.
-- reading: 3.3.17 | exactDurable | Kāśikā on sthira as kālāntarasthāyin before separate lexical additions | Root and semantic role of the referent with its temporal persistence | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactDurable : RuleExact "3.3.17" (agentGrant lasting) LastingAgent := by
  refine ⟨?_, ⟨propose (actor "sṛ" [.durable]) .ghan, by decide⟩,
    ⟨propose (base "sṛ" [] [.durable]) .ghan, by decide⟩⟩
  intro q
  simp [agent_iff,lasting,has,LastingAgent,and_assoc]

def action := applyTo (fun x => x.meaning == .action) Input.sounds [.ghan]

def Event (q : Query) := q.x.meaning = .action ∧ Gives q .ghan

-- coverage: 3.3.18 | exactAction | Grant default ghañ for the action abstracted from any verbal root.
-- reading: 3.3.18 | exactAction | Kāśikā on nominalized action before particular lexical and affix exceptions, with no number restriction | Arbitrary verbal base, preverbs and intended denotation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactAction : RuleExact "3.3.18" action Event := by
  refine ⟨?_, ⟨propose (base "pac") .ghan, by decide⟩,
    ⟨propose (actor "pac") .ghan, by decide⟩⟩
  intro q
  simp [action,apply_iff,Event,Gives]

/-! ## The first ghañ exceptions

The iṅ of 3.3.21 is the reading/study root, including in the
source-of-instruction reading of upādhyāya. The extra provisions on
feminine forms and śṝ are separate. For a marker-bearing citation
we supply the phonological root separately in the examples.
The bare condition in 3.3.24 is checked before any later prādi
compound. An outer compound with pra is no evidence that the verb
itself has a preverb.

For 3.3.28 both pūṅ and pūñ are included, with the two prefix groups
in order. In 3.3.29 either gṝ is admitted with either prefix, whereas
3.3.30 takes only the scattering kṝ. The long vocalic ṝ here follows
the pinned text, the examples and
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.29.htm .
-/

private def marked (lemma stem : String) (ps : List Preverb := []) (facts : List Feature := []) :=
  {base stem ps facts with key := lemma}

private def named (x : Input) (r : Role) :=
  {x with meaning := .participant r true}

def studyTest (x : Input) :=
  x.key == "iṅ"

def StudyReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "iṅ" ∧
    Gives q .ghan

-- coverage: 3.3.21 | exactStudy | Grant ghañ with iṅ in the common action and naming domain.
-- reading: 3.3.21 | exactStudy | Kāśikā on iṅ before the separate feminine and śṝ proposals | Marked root, actual base, nominal sense and full preverb history | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactStudy : RuleExact "3.3.21" (select studyTest [.ghan]) StudyReading := by
  refine ⟨?_, ⟨propose (named (marked "iṅ" "i" [.upa,.adhi]) .source) .ghan, by decide⟩,
    ⟨propose (marked "iṇ" "i" [.adhi]) .ghan, by decide⟩⟩
  intro q
  simp [one,studyTest,StudyReading,has,next_iff,and_assoc,or_assoc]

def prefixedSoundTest (x : Input) :=
  x.key == "ru" && !x.preverbs.isEmpty

def PrefixedSoundReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "ru" ∧ q.x.preverbs ≠ [] ∧
    Gives q .ghan

-- coverage: 3.3.22 | exactPrefixedSound | Give ghañ to ru when it has an upasarga.
-- reading: 3.3.22 | exactPrefixedSound | Kāśikā on rauti with any preverb before the later āṅ option | Lexical root, nominal sense and ordered preverbs | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactPrefixedSound : RuleExact "3.3.22" (select prefixedSoundTest [.ghan]) PrefixedSoundReading := by
  refine ⟨?_, ⟨propose (base "ru" [.upa]) .ghan, by decide⟩,
    ⟨propose (base "ru") .ghan, by decide⟩⟩
  intro q
  simp [one,prefixedSoundTest,PrefixedSoundReading,has,next_iff,and_assoc,or_assoc]

def togetherTest (x : Input) :=
  nextTo x .sam && ["yu","dru","du"].contains x.key

def TogetherReading (q : Query) :=
  Ordinary q.x ∧ With q.x .sam ∧
    (q.x.key = "yu" ∨ q.x.key = "dru" ∨ q.x.key = "du") ∧
    Gives q .ghan

-- coverage: 3.3.23 | exactTogether | Grant ghañ after yu, dru and du with governing sam.
-- reading: 3.3.23 | exactTogether | Kāśikā list with sam as upapada | Root identity, preverb history and nominal interpretation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactTogether : RuleExact "3.3.23" (select togetherTest [.ghan]) TogetherReading := by
  refine ⟨?_, ⟨propose (base "dru" [.sam]) .ghan, by decide⟩,
    ⟨propose (base "yu" [.pra]) .ghan, by decide⟩⟩
  intro q
  simp [one,togetherTest,TogetherReading,has,next_iff,and_assoc,or_assoc]

def withoutPrefixTest (x : Input) :=
  x.preverbs.isEmpty && ["śri","nī","bhū"].contains x.key

def WithoutPrefixReading (q : Query) :=
  Ordinary q.x ∧ q.x.preverbs = [] ∧
    (q.x.key = "śri" ∨ q.x.key = "nī" ∨ q.x.key = "bhū") ∧
    Gives q .ghan

-- coverage: 3.3.24 | exactWithoutPrefix | Grant ghañ on bare śri, nī and bhū.
-- reading: 3.3.24 | exactWithoutPrefix | Kāśikā excluding preverbs of the verb but allowing independent compound material | Lexical root, ordered preverbs and intended nominal sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactWithoutPrefix : RuleExact "3.3.24" (select withoutPrefixTest [.ghan]) WithoutPrefixReading := by
  refine ⟨?_, ⟨propose (base "bhū") .ghan, by decide⟩,
    ⟨propose (base "bhū" [.pra]) .ghan, by decide⟩⟩
  intro q
  simp [one,withoutPrefixTest,WithoutPrefixReading,has,next_iff,and_assoc,or_assoc]

def apartTest (x : Input) :=
  ["kṣu","śru"].contains x.key && nextTo x .vi

def ApartReading (q : Query) :=
  Ordinary q.x ∧ (q.x.key = "kṣu" ∨ q.x.key = "śru") ∧ With q.x .vi ∧
    Gives q .ghan

-- coverage: 3.3.25 | exactApart | Select ghañ with vi and kṣu or śru.
-- reading: 3.3.25 | exactApart | Kāśikā on vi with the two roots as a local exception to ap | Verbal lexeme, nominal sense and preverb history | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactApart : RuleExact "3.3.25" (select apartTest [.ghan]) ApartReading := by
  refine ⟨?_, ⟨propose (base "śru" [.vi]) .ghan, by decide⟩,
    ⟨propose (base "kṣu") .ghan, by decide⟩⟩
  intro q
  simp [one,apartTest,ApartReading,has,next_iff,and_assoc,or_assoc]

def leadingTest (x : Input) :=
  x.key == "nī" && (nextTo x .ava || nextTo x .ud)

def LeadingReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "nī" ∧ (With q.x .ava ∨ With q.x .ud) ∧
    Gives q .ghan

-- coverage: 3.3.26 | exactLeading | Give ghañ to nī with ava or ud.
-- reading: 3.3.26 | exactLeading | Kāśikā on nayati independent of the separate bahulam formations | Lexical verb, nominal reading and prefix analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactLeading : RuleExact "3.3.26" (select leadingTest [.ghan]) LeadingReading := by
  refine ⟨?_, ⟨propose (base "nī" [.ud]) .ghan, by decide⟩,
    ⟨propose (base "nī" [.pra]) .ghan, by decide⟩⟩
  intro q
  simp [one,leadingTest,LeadingReading,has,next_iff,and_assoc,or_assoc]

def forwardTest (x : Input) :=
  nextTo x .pra && ["dru","stu","sru"].contains x.key

def ForwardReading (q : Query) :=
  Ordinary q.x ∧ With q.x .pra ∧
    (q.x.key = "dru" ∨ q.x.key = "stu" ∨ q.x.key = "sru") ∧
    Gives q .ghan

-- coverage: 3.3.27 | exactForward | Grant ghañ to pra with dru, stu or sru.
-- reading: 3.3.27 | exactForward | Kāśikā enumeration of the three pra constructions | Root, full preverb analysis and intended denotation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactForward : RuleExact "3.3.27" (select forwardTest [.ghan]) ForwardReading := by
  refine ⟨?_, ⟨propose (base "sru" [.pra]) .ghan, by decide⟩,
    ⟨propose (base "sru") .ghan, by decide⟩⟩
  intro q
  simp [one,forwardTest,ForwardReading,has,next_iff,and_assoc,or_assoc]

def purifyOrCutTest (x : Input) :=
  (["pūṅ","pūñ"].contains x.key && nextTo x .nis) ||
    (x.key == "lūñ" && nextTo x .abhi)

def PurifyOrCutReading (q : Query) :=
  Ordinary q.x ∧ (((q.x.key = "pūṅ" ∨ q.x.key = "pūñ") ∧ With q.x .nis) ∨
    (q.x.key = "lūñ" ∧ With q.x .abhi)) ∧
    Gives q .ghan

-- coverage: 3.3.28 | exactPurifyOrCut | Pair nis with both pū entries and abhi with lūñ for ghañ.
-- reading: 3.3.28 | exactPurifyOrCut | Kāśikā on the two ordered pairs with both homonymous pū entries | Marked lexical entries, governed preverb and nominal meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactPurifyOrCut : RuleExact "3.3.28" (select purifyOrCutTest [.ghan]) PurifyOrCutReading := by
  refine ⟨?_, ⟨propose (marked "pūñ" "pū" [.nis]) .ghan, by decide⟩,
    ⟨propose (marked "lūñ" "lū" [.nis]) .ghan, by decide⟩⟩
  intro q
  simp [one,purifyOrCutTest,PurifyOrCutReading,has,next_iff,and_assoc,or_assoc]

def soundOrSwallowTest (x : Input) :=
  ["gṝ.sound","gṝ.swallow"].contains x.key && (nextTo x .ud || nextTo x .ni)

def SoundOrSwallowReading (q : Query) :=
  Ordinary q.x ∧ (q.x.key = "gṝ.sound" ∨ q.x.key = "gṝ.swallow") ∧
    (With q.x .ud ∨ With q.x .ni) ∧
    Gives q .ghan

-- coverage: 3.3.29 | exactSoundOrSwallow | Allow ud or ni with either the sound or swallowing gṝ for ghañ.
-- reading: 3.3.29 | exactSoundOrSwallow | Kāśikā with Nyāsa on the two homonymous lexical roots | Disambiguated citation, actual sounds, preverbs and nominal interpretation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactSoundOrSwallow : RuleExact "3.3.29" (select soundOrSwallowTest [.ghan]) SoundOrSwallowReading := by
  refine ⟨?_, ⟨propose (marked "gṝ.sound" "gṝ" [.ud]) .ghan, by decide⟩,
    ⟨propose (marked "gṝ.swallow" "gṝ") .ghan, by decide⟩⟩
  intro q
  simp [one,soundOrSwallowTest,SoundOrSwallowReading,has,next_iff,and_assoc,or_assoc]

def scatterTest (x : Input) :=
  x.key == "kṝ.scatter" && (nextTo x .ud || nextTo x .ni) && has x .grain

def ScatterReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "kṝ.scatter" ∧
    (With q.x .ud ∨ With q.x .ni) ∧ .grain ∈ q.x.facts ∧
    Gives q .ghan

-- coverage: 3.3.30 | exactScatter | Give ghañ to the scattering kṝ with ud or ni concerning grain.
-- reading: 3.3.30 | exactScatter | Kāśikā carrying both preverbs and excluding the homonymous root of injury | Lexical identity of kṝ, preverb history, nominal reading and object matter | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactScatter : RuleExact "3.3.30" (select scatterTest [.ghan]) ScatterReading := by
  refine ⟨?_, ⟨propose (marked "kṝ.scatter" "kṝ" [.ni] [.grain]) .ghan, by decide⟩,
    ⟨propose (marked "kṝ.harm" "kṝ" [.ni] [.grain]) .ghan, by decide⟩⟩
  intro q
  simp [one,scatterTest,ScatterReading,has,next_iff,and_assoc,or_assoc]

/-! ## Preverb and denotation together

For 3.3.32–34 the covering root is stṝñ (long vowel as printed under
3.3.33 in https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.33.htm).
The two grants with vi have different conditions. Extensive means
breadth, as of a cloth. Speech includes verbal or sound material.
A metre means a vṛtta such as a variety of paṅkti. The derivative
can be a constituent of its name.

The abhreṣa of 3.3.37 concerns fulfilment of what is prescribed.
The judgement that it was accomplished is about that prescription.
Anupātyaya in 3.3.38 instead involves a turn coming in sequence
without skipping. We keep the ordered triples of 3.3.37 together.

The hand in 3.3.40 indicates proximity of the object for direct
taking without some further device. The separate ban on uccaya is
a vārttika. Nyāsa also discusses priority over the niś-ci default.
See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.40.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.58.htm .
-/

def praiseTest (x : Input) :=
  x.key == "stu" && nextTo x .sam && has x .sacrifice

def PraiseReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "stu" ∧ With q.x .sam ∧ .sacrifice ∈ q.x.facts ∧
    Gives q .ghan

-- coverage: 3.3.31 | exactPraise | Grant ghañ for sam with stu in sacrificial use.
-- reading: 3.3.31 | exactPraise | Kāśikā on the ritual context including the singers’ gathering place | Root, nominal meaning, prefix history and ritual context | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactPraise : RuleExact "3.3.31" (select praiseTest [.ghan]) PraiseReading := by
  refine ⟨?_, ⟨propose (named (base "stu" [.sam] [.sacrifice]) .locus) .ghan, by decide⟩,
    ⟨propose (base "stu" [.sam]) .ghan, by decide⟩⟩
  intro q
  simp [one,praiseTest,PraiseReading,has,next_iff,and_assoc,or_assoc]

def spreadTest (x : Input) :=
  x.key == "stṝñ" && nextTo x .pra && !has x .sacrifice

def SpreadReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "stṝñ" ∧ With q.x .pra ∧ .sacrifice ∉ q.x.facts ∧
    Gives q .ghan

-- coverage: 3.3.32 | exactSpread | Grant ghañ for pra with stṝñ outside sacrifice.
-- reading: 3.3.32 | exactSpread | Kāśikā on the covering root excluding the ritual use | Marked root, preverbs, sacrificial context and nominal meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactSpread : RuleExact "3.3.32" (select spreadTest [.ghan]) SpreadReading := by
  refine ⟨?_, ⟨propose (marked "stṝñ" "stṝ" [.pra]) .ghan, by decide⟩,
    ⟨propose (marked "stṝñ" "stṝ" [.pra] [.sacrifice]) .ghan, by decide⟩⟩
  intro q
  simp [one,spreadTest,SpreadReading,has,next_iff,and_assoc,or_assoc]

def extentTest (x : Input) :=
  x.key == "stṝñ" && nextTo x .vi && has x .extensive && !has x .speech

def ExtentReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "stṝñ" ∧ With q.x .vi ∧
    .extensive ∈ q.x.facts ∧ .speech ∉ q.x.facts ∧
    Gives q .ghan

-- coverage: 3.3.33 | exactExtent | Select ghañ on vi with stṝñ for breadth outside the domain of speech.
-- reading: 3.3.33 | exactExtent | Kāśikā reading vau as vi and prathana as extensiveness | Root, actual sounds, ordered preverbs, nominal reading, extent and subject matter | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactExtent : RuleExact "3.3.33" (select extentTest [.ghan]) ExtentReading := by
  refine ⟨?_, ⟨propose (marked "stṝñ" "stṝ" [.vi] [.extensive]) .ghan, by decide⟩,
    ⟨propose (marked "stṝñ" "stṝ" [.vi] [.extensive,.speech]) .ghan, by decide⟩⟩
  intro q
  simp [one,extentTest,ExtentReading,has,next_iff,and_assoc,or_assoc]

def metreTest (x : Input) :=
  x.key == "stṝñ" && nextTo x .vi && has x .metre && has x .constituent

def MetreReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "stṝñ" ∧ With q.x .vi ∧
    .metre ∈ q.x.facts ∧ .constituent ∈ q.x.facts ∧
    Gives q .ghan

-- coverage: 3.3.34 | exactMetre | Grant ghañ for vi with stṝñ as part of a metrical name.
-- reading: 3.3.34 | exactMetre | Kāśikā on chandas as a metre and the locative as containment in its name | Verbal entry, preverb history, nominal meaning, metre and participation in the name | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactMetre : RuleExact "3.3.34" (select metreTest [.ghan]) MetreReading := by
  refine ⟨?_, ⟨propose (marked "stṝñ" "stṝ" [.vi] [.metre,.constituent]) .ghan, by decide⟩,
    ⟨propose (marked "stṝñ" "stṝ" [.vi] [.metre]) .ghan, by decide⟩⟩
  intro q
  simp [one,metreTest,MetreReading,has,next_iff,and_assoc,or_assoc]

def liftTest (x : Input) :=
  x.key == "grah" && nextTo x .ud

def LiftReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "grah" ∧ With q.x .ud ∧
    Gives q .ghan

-- coverage: 3.3.35 | exactLift | Grant ghañ from grah with ud.
-- reading: 3.3.35 | exactLift | Kāśikā main clause before the extra Vedic spoon forms and h substitution | Verbal root, ordered preverbs and nominal interpretation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactLift : RuleExact "3.3.35" (select liftTest [.ghan]) LiftReading := by
  refine ⟨?_, ⟨propose (base "grah" [.ud]) .ghan, by decide⟩,
    ⟨propose (base "grah" [.ni]) .ghan, by decide⟩⟩
  intro q
  simp [one,liftTest,LiftReading,has,next_iff,and_assoc,or_assoc]

def fistTest (x : Input) :=
  x.key == "grah" && nextTo x .sam && has x .clenchedFingers

def FistReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "grah" ∧ With q.x .sam ∧ .clenchedFingers ∈ q.x.facts ∧
    Gives q .ghan

-- coverage: 3.3.36 | exactFist | Restrict sam with grah under this grant to the grasp of a fist.
-- reading: 3.3.36 | exactFist | Kāśikā on clenched fingers, excluding collecting grain | Root, prefix history, nominal meaning and the physical grip | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactFist : RuleExact "3.3.36" (select fistTest [.ghan]) FistReading := by
  refine ⟨?_, ⟨propose (base "grah" [.sam] [.clenchedFingers]) .ghan, by decide⟩,
    ⟨propose (base "grah" [.sam] [.grain]) .ghan, by decide⟩⟩
  intro q
  simp [one,fistTest,FistReading,has,next_iff,and_assoc,or_assoc]

/-- Tattvabodhinī on 3.3.37 reads dyūta as play with dice or
comparable gaming implements. The material of play is a separate
fact. An unrelated game and a discussion of dice outside play both
fail the combined test.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.37.htm -/
def orderedPairsTest (x : Input) :=
  (x.key == "nī" && nextTo x .pari && has x .game && (has x .dice || has x .diceLike)) ||
    (x.key == "iṇ" && nextTo x .ni && has x .prescribed && has x .accomplished)

def OrderedPairsReading (q : Query) :=
  Ordinary q.x ∧ ((q.x.key = "nī" ∧ With q.x .pari ∧ .game ∈ q.x.facts ∧
    (.dice ∈ q.x.facts ∨ .diceLike ∈ q.x.facts)) ∨
    (q.x.key = "iṇ" ∧ With q.x .ni ∧ .prescribed ∈ q.x.facts ∧ .accomplished ∈ q.x.facts)) ∧
    Gives q .ghan

-- coverage: 3.3.37 | exactOrderedPairs | Pair pari and nī in play with dice or the like, ni and iṇ in due observance, each with ghañ.
-- reading: 3.3.37 | exactOrderedPairs | Kāśikā and Nyāsa on two ordered correspondences and abhreṣa | Root identities, nominal sense, governing preverb, play and its implements, performance of what is due | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactOrderedPairs : RuleExact "3.3.37" (select orderedPairsTest [.ghan]) OrderedPairsReading := by
  refine ⟨?_, ⟨propose (marked "iṇ" "i" [.ni] [.prescribed,.accomplished]) .ghan, by decide⟩,
    ⟨propose (base "nī" [.ni] [.game]) .ghan, by decide⟩⟩
  intro q
  simp [one,orderedPairsTest,OrderedPairsReading,has,next_iff,and_assoc,or_assoc]

theorem dyutaControls :
    select orderedPairsTest [.ghan] (propose (base "nī" [.pari] [.game,.dice]) .ghan) = true ∧
    select orderedPairsTest [.ghan] (propose (base "nī" [.pari] [.game,.diceLike]) .ghan) = true ∧
    select orderedPairsTest [.ghan] (propose (base "nī" [.pari] [.game]) .ghan) = false ∧
    select orderedPairsTest [.ghan] (propose (base "nī" [.pari] [.dice]) .ghan) = false ∧
    select orderedPairsTest [.ghan] (propose (base "nī" [.ni] [.game,.dice]) .ghan) = false := by
  decide

def sequenceTest (x : Input) :=
  x.key == "iṇ" && nextTo x .pari && has x .turn && !has x .skipped

def SequenceReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "iṇ" ∧ With q.x .pari ∧
    .turn ∈ q.x.facts ∧ .skipped ∉ q.x.facts ∧
    Gives q .ghan

-- coverage: 3.3.38 | exactSequence | Give ghañ to pari with iṇ for an unskipped turn.
-- reading: 3.3.38 | exactSequence | Kāśikā on taking one's due place in the sequence, excluding lapse of time | Lexical entry, preverbs, nominal reading and turn sequence | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactSequence : RuleExact "3.3.38" (select sequenceTest [.ghan]) SequenceReading := by
  refine ⟨?_, ⟨propose (marked "iṇ" "i" [.pari] [.turn]) .ghan, by decide⟩,
    ⟨propose (marked "iṇ" "i" [.pari] [.turn,.skipped]) .ghan, by decide⟩⟩
  intro q
  simp [one,sequenceTest,SequenceReading,has,next_iff,and_assoc,or_assoc]

def sleepTest (x : Input) :=
  x.key == "śī" && (nextTo x .vi || nextTo x .upa) && has x .turn

def SleepReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "śī" ∧ (With q.x .vi ∨ With q.x .upa) ∧ .turn ∈ q.x.facts ∧
    Gives q .ghan

-- coverage: 3.3.39 | exactSleep | Grant ghañ from śī in the turn-taking sense with vi or upa.
-- reading: 3.3.39 | exactSleep | Kāśikā on paryāya with śete under either preverb | Lexical root, preverb analysis, nominal reading and turn-taking sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactSleep : RuleExact "3.3.39" (select sleepTest [.ghan]) SleepReading := by
  refine ⟨?_, ⟨propose (base "śī" [.upa] [.turn]) .ghan, by decide⟩,
    ⟨propose (base "śī" [.vi]) .ghan, by decide⟩⟩
  intro q
  simp [one,sleepTest,SleepReading,has,next_iff,and_assoc,or_assoc]

def gatherTest (x : Input) :=
  x.key == "ci" && has x .nearby && !has x .theft

def GatherReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "ci" ∧ .nearby ∈ q.x.facts ∧ .theft ∉ q.x.facts ∧
    Gives q .ghan

-- coverage: 3.3.40 | exactGather | Give ghañ to ci for taking something within reach without theft.
-- reading: 3.3.40 | exactGather | Kāśikā and Nyāsa on direct accessibility, prior to the proposed uccaya prohibition | Lexical root, nominal analysis, accessibility of what is taken and theft status | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactGather : RuleExact "3.3.40" (select gatherTest [.ghan]) GatherReading := by
  refine ⟨?_, ⟨propose (base "ci" [.pra] [.nearby]) .ghan, by decide⟩,
    ⟨propose (base "ci" [.pra] [.nearby,.theft]) .ghan, by decide⟩⟩
  intro q
  simp [one,gatherTest,GatherReading,has,next_iff,and_assoc,or_assoc]

/-! ## Initial substitution on ci

The operation targets only the first sound. Even a longer base
containing a second c keeps that sound. This is the point made about
yaṅ-luk in Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.41.htm .
The tags are denotations, with dwelling a place of residence,
piledObject a citi, body the aggregate of limbs and assemblingHeap
the bringing together of scattered material. Mere multiplicity does
not suffice. A saṃgha in 3.3.42 is an aggregate of animate beings,
distinguished from an arrangement one above another.
-/

def firstK (x : Input) := String.mk ('k' :: x.sounds.toList.drop 1)

def collect (test : Input → Bool) :=
  applyTo (fun x => nominal x.meaning && x.key == "ci" &&
    x.sounds.toList.head? == some 'c' && test x) firstK [.ghan]

def Changed (q : Query) :=
  ∃ tail, q.x.sounds.toList = 'c' :: tail ∧ Result q (String.mk ('k' :: tail)) .ghan

private theorem collect_iff (test : Input → Bool) (q : Query) :
    collect test q = true ↔
      Ordinary q.x ∧ q.x.key = "ci" ∧ test q.x = true ∧ Changed q := by
  cases e : q.x.sounds.data <;>
    simp [collect,apply_iff,nominal_iff,Changed,firstK,e,and_assoc,and_left_comm,and_comm]

def heap (x : Input) := [Feature.dwelling,.piledObject,.body,.assemblingHeap].any (has x)

def HeapReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "ci" ∧
  (.dwelling ∈ q.x.facts ∨ .piledObject ∈ q.x.facts ∨
   .body ∈ q.x.facts ∨ .assemblingHeap ∈ q.x.facts) ∧ Changed q

private def heapSite := named (base "ci" [.ni] [.dwelling]) .locus

-- coverage: 3.3.41 | exactHeap | Give ci initial k and ghañ for residence, citi, body or gathering into a heap.
-- reading: 3.3.41 | exactHeap | Kāśikā with Nyāsa on changing the initial alone, excluding mere abundance | Lexical source, actual stem sounds, preverbs, nominal meaning and denoted aggregate | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactHeap : RuleExact "3.3.41" (collect heap) HeapReading := by
  refine ⟨?_, ⟨⟨heapSite,[.ni],"ki",.ghan⟩, by decide⟩,
    ⟨⟨heapSite,[.ni],"ci",.ghan⟩, by decide⟩⟩
  intro q
  simp [collect_iff,heap,HeapReading,has]

def community (x : Input) :=
  has x .group && has x .animate && !has x .orderedAboveBelow

def CommunityReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "ci" ∧ .group ∈ q.x.facts ∧ .animate ∈ q.x.facts ∧
    .orderedAboveBelow ∉ q.x.facts ∧ Changed q

private def guild (properties : List Feature) :=
  named (base "ci" [.ni] properties) .object

-- coverage: 3.3.42 | exactCommunity | Apply the same initial k and ghañ for a living community without upper-lower ordering.
-- reading: 3.3.42 | exactCommunity | Kāśikā on a saṃgha of living beings and the inherited initial substitution | Actual stem and preverbs, nominal sense, animacy, grouping and ordering | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactCommunity : RuleExact "3.3.42" (collect community) CommunityReading := by
  refine ⟨?_, ⟨⟨guild [.group,.animate],[.ni],"ki",.ghan⟩, by decide⟩,
    ⟨⟨guild [.group,.animate,.orderedAboveBelow],[.ni],"ki",.ghan⟩, by decide⟩⟩
  intro q
  simp [collect_iff,community,CommunityReading,has,and_assoc]

theorem tailPreserved (x : Input) (cs : List Char)
    (e : x.sounds.toList = 'c' :: cs) :
    (firstK x).toList = 'k' :: cs := by
  change x.sounds.data = 'c' :: cs at e
  simp [firstK,e]

/-! ## Interaction and extent

Both prescriptions explicitly specialize to bhāva. A relation gives
the directed performances of the relevant action in the described
episode. A reciprocal exchange requires distinct parties acting in
both directions. A different pair elsewhere in the same relation can
also participate. Gender is that intended for the action noun.
We compute the initial ṇac grant before the particular distributions
under 3.3.113 discussed by Kāśikā, including vyatīkṣā and vyāvacorī.

An extent supplies all relevant parts of the subject and the parts
reached by the action or quality. Inuṇ is the sole suffix of this
grant. A second bhāve excludes concurrent ghañ by 3.1.94 in this
sense. Lyuṭ by bahulam and the further aṇ of 5.4.15 are separate.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.44.htm
-/

structure Exchange where
  q : Query
  acts : List (Nat × Nat)

def exchange (e : Exchange) :=
  e.acts.any (fun p => p.1 != p.2 && e.acts.contains (p.2,p.1)) &&
    applyTo (fun x => x.meaning == .action && has x .feminine) Input.sounds [.nac] e.q

def Reciprocal (e : Exchange) :=
  (∃ i j, (i,j) ∈ e.acts ∧ i ≠ j ∧ (j,i) ∈ e.acts) ∧
    e.q.x.meaning = .action ∧ .feminine ∈ e.q.x.facts ∧ Gives e.q .nac

private def shouting := propose (base "kruś" [.vi,.ava] [.feminine]) .nac

-- coverage: 3.3.43 | exactExchange | Select ṇac for a feminine action noun expressing mutual performance.
-- reading: 3.3.43 | exactExchange | Kāśikā on reciprocal action at the initial grant before the usage-specific adjustments under 3.3.113 | Root and preverbs, action reading, gender and directed acts in the same episode | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactExchange : RuleExact "3.3.43" exchange Reciprocal := by
  refine ⟨?_, ⟨⟨shouting,[(1,2),(2,1)]⟩, by decide⟩,
    ⟨⟨shouting,[(1,2),(2,3)]⟩, by decide⟩⟩
  intro q
  simp [exchange,List.any_eq_true,Prod.exists,apply_iff,has,Reciprocal,Gives,and_assoc]

structure Extent where
  q : Query
  parts : List Nat
  reached : List Nat

def full (e : Extent) :=
  !e.parts.isEmpty && e.parts.all e.reached.contains &&
    applyTo (fun x => x.meaning == .action) Input.sounds [.inun] e.q

def Pervasion (e : Extent) :=
  e.parts ≠ [] ∧ (∀ i ∈ e.parts, i ∈ e.reached) ∧
    e.q.x.meaning = .action ∧ Gives e.q .inun

private def roar (a : Affix) := propose (base "ru" [.sam]) a

-- coverage: 3.3.44 | exactPervasion | Choose inuṇ in the action sense for pervasion of the whole subject.
-- reading: 3.3.44 | exactPervasion | Kāśikā and Nyāsa on abhividhi with the repeated bhāve excluding ghañ, before separate lyuṭ usage | Root, intended meaning, parts of the subject and reach of the action or quality | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactPervasion : RuleExact "3.3.44" full Pervasion := by
  refine ⟨?_, ⟨⟨roar .inun,[0,1],[1,0]⟩, by decide⟩,
    ⟨⟨roar .inun,[0,1],[1]⟩, by decide⟩⟩
  intro q
  simp [full,List.all_eq_true,apply_iff,Pervasion,Gives,and_assoc]

/-! ## Further restrictions on ghañ and its options

From 3.3.45 the earlier ghañ resumes. The curse is an imprecation,
lipsā a desire to acquire. The grain species under 3.3.48 is the
nīvāra rice of the commentary, distinct from grain as subject matter
in 3.3.30. A doubling of vowels such as ni to nī is a later operation.

In 3.3.49 we follow Nyāsa on the backward reach of vibhāṣā, admitting
an ac reading with śri (as in sam-ud-śri) and no ap alternative for
the remaining roots. Yu denotes the lexical root of yauti. Pū covers
both marker variants as above. In 3.3.50 the marked pair is the same
for ru and plu even though 3.3.22 otherwise grants prefixed ru ghañ.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.49.htm
-/

def curseTest (x : Input) :=
  x.key == "grah" && (nextTo x .ava || nextTo x .ni) && has x .curse

def CurseReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "grah" ∧
    (With q.x .ava ∨ With q.x .ni) ∧ .curse ∈ q.x.facts ∧
    Gives q .ghan

-- coverage: 3.3.45 | exactCurse | Grant ghañ on ava or ni with grah in a curse.
-- reading: 3.3.45 | exactCurse | Kāśikā taking ākrośa as an imprecation with resumption of ghañ | Lexical root, prefix sequence, nominal meaning and intended force | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactCurse : RuleExact "3.3.45" (select curseTest [.ghan]) CurseReading := by
  refine ⟨?_, ⟨propose (base "grah" [.ni] [.curse]) .ghan, by decide⟩,
    ⟨propose (base "grah" [.ava]) .ghan, by decide⟩⟩
  intro q
  simp [one,curseTest,CurseReading,has,next_iff,and_assoc,or_assoc]

def seekTest (x : Input) :=
  x.key == "grah" && nextTo x .pra && has x .seekingGain

def SeekReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "grah" ∧ With q.x .pra ∧ .seekingGain ∈ q.x.facts ∧
    Gives q .ghan

-- coverage: 3.3.46 | exactSeek | Select ghañ from pra with grah in seeking to obtain something.
-- reading: 3.3.46 | exactSeek | Kāśikā on lipsā retaining grah | Lexeme, preverbs, intended noun sense and desire to obtain | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactSeek : RuleExact "3.3.46" (select seekTest [.ghan]) SeekReading := by
  refine ⟨?_, ⟨propose (base "grah" [.pra] [.seekingGain]) .ghan, by decide⟩,
    ⟨propose (base "grah" [.pra]) .ghan, by decide⟩⟩
  intro q
  simp [one,seekTest,SeekReading,has,next_iff,and_assoc,or_assoc]

def ritualTest (x : Input) :=
  x.key == "grah" && nextTo x .pari && has x .sacrifice

def RitualReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "grah" ∧ With q.x .pari ∧ .sacrifice ∈ q.x.facts ∧
    Gives q .ghan

-- coverage: 3.3.47 | exactRitual | Select ghañ for pari with grah in a sacrificial use.
-- reading: 3.3.47 | exactRitual | Kāśikā on the ritual denotation of the derivative | Lexeme, preverb sequence, denotation and ritual setting | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactRitual : RuleExact "3.3.47" (select ritualTest [.ghan]) RitualReading := by
  refine ⟨?_, ⟨propose (base "grah" [.pari] [.sacrifice]) .ghan, by decide⟩,
    ⟨propose (base "grah" [.pari]) .ghan, by decide⟩⟩
  intro q
  simp [one,ritualTest,RitualReading,has,next_iff,and_assoc,or_assoc]

def riceTest (x : Input) :=
  ["vṛṅ","vṛñ"].contains x.key && nextTo x .ni && has x .wildRice

def RiceReading (q : Query) :=
  Ordinary q.x ∧ (q.x.key = "vṛṅ" ∨ q.x.key = "vṛñ") ∧
    With q.x .ni ∧ .wildRice ∈ q.x.facts ∧
    Gives q .ghan

-- coverage: 3.3.48 | exactRice | Select ghañ with ni and either vṛṅ or vṛñ in naming nīvāra rice.
-- reading: 3.3.48 | exactRice | Kāśikā taking dhānya as a species of rice with both vṛ entries | Marked root identity, actual sounds, prefix history, role and intended grain species | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactRice : RuleExact "3.3.48" (select riceTest [.ghan]) RiceReading := by
  refine ⟨?_, ⟨propose (named (marked "vṛñ" "vṛ" [.ni] [.wildRice]) .object) .ghan, by decide⟩,
    ⟨propose (named (marked "vṛṅ" "vṛ" [.ni] [.grain]) .object) .ghan, by decide⟩⟩
  intro q
  simp [one,riceTest,RiceReading,has,next_iff,and_assoc,or_assoc]

def rising (x : Input) := nextTo x .ud && x.key == "śri"

def upwards (q : Query) :=
  select rising [.ghan,.ac] q ||
  select (fun x => nextTo x .ud && ["yu","pūṅ","pūñ","dru"].contains x.key) [.ghan] q

def Upwards (q : Query) :=
  Ordinary q.x ∧ With q.x .ud ∧
    ((q.x.key = "śri" ∧ (Gives q .ghan ∨ Gives q .ac)) ∨
     ((q.x.key = "yu" ∨ q.x.key = "pūṅ" ∨ q.x.key = "pūñ" ∨
       q.x.key = "dru") ∧ Gives q .ghan))

-- coverage: 3.3.49 | exactUpwards | Give ud with śri either ghañ or ac and ud with yu, pū or dru ghañ alone.
-- reading: 3.3.49 | exactUpwards | Kāśikā and Nyāsa limiting the backward option from 3.3.50 to śri | Disambiguated lexical root, actual preverb stack and nominal analysis | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.49.htm
theorem exactUpwards : RuleExact "3.3.49" upwards Upwards := by
  refine ⟨?_, ⟨propose (base "śri" [.sam,.ud]) .ac, by decide⟩,
    ⟨propose (base "yu" [.ud]) .ap, by decide⟩⟩
  intro q
  simp [upwards,rising,one,two,Upwards,next_iff,and_assoc,and_or_left,or_and_right]

def cryOrFloatTest (x : Input) :=
  nextTo x .aa && ["ru","plu"].contains x.key

def CryOrFloatReading (q : Query) :=
  Ordinary q.x ∧ With q.x .aa ∧ (q.x.key = "ru" ∨ q.x.key = "plu") ∧
    (Gives q .ghan ∨ Gives q .ap)

-- coverage: 3.3.50 | exactCryOrFloat | Offer either ghañ or ap for ru and plu with āṅ.
-- reading: 3.3.50 | exactCryOrFloat | Kāśikā alternatives ārāva and ārava, āplāva and āplava | Root, governed preverb including āṅ and intended nominal sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactCryOrFloat : RuleExact "3.3.50" (select cryOrFloatTest [.ghan,.ap]) CryOrFloatReading := by
  refine ⟨?_, ⟨propose (base "ru" [.aa]) .ap, by decide⟩,
    ⟨propose (base "plu" [.aa]) .ac, by decide⟩⟩
  intro q
  simp [two,cryOrFloatTest,CryOrFloatReading,has,next_iff,and_assoc,or_assoc]

def droughtTest (x : Input) :=
  x.key == "grah" && nextTo x .ava && has x .rain && has x .due && !has x .occurred

def DroughtReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "grah" ∧ With q.x .ava ∧
    .rain ∈ q.x.facts ∧ .due ∈ q.x.facts ∧ .occurred ∉ q.x.facts ∧
    (Gives q .ghan ∨ Gives q .ap)

-- coverage: 3.3.51 | exactDrought | Offer ghañ and ap with ava and grah where expected rain has failed.
-- reading: 3.3.51 | exactDrought | Kāśikā on the absence of rain due at that time, carrying vibhāṣā | Lexical entry, prefix, intended noun and timing and occurrence of rain | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactDrought : RuleExact "3.3.51" (select droughtTest [.ghan,.ap]) DroughtReading := by
  refine ⟨?_, ⟨propose (base "grah" [.ava] [.rain,.due]) .ghan, by decide⟩,
    ⟨propose (base "grah" [.ava] [.rain,.due,.occurred]) .ghan, by decide⟩⟩
  intro q
  simp [two,droughtTest,DroughtReading,has,next_iff,and_assoc,or_assoc]

/- The cord in 3.3.52 is identified by its use in suspending a
balance, regardless of the occupation of its user. The rein in
3.3.53 is for controlling an animal harnessed to a vehicle, never a
ray of light. Both readings denote an instrument. In 3.3.54 the
wrap is a particular covering and the verbal citation excludes vṛṅ.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.53.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.54.htm -/

private def cord (uses : List Feature) := named (base "grah" [.pra] (.cord :: uses)) .instrument

def balanceTest (x : Input) :=
  x.key == "grah" && nextTo x .pra && x.meaning == .participant .instrument true &&
    has x .cord && has x .suspendingScales

def BalanceReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "grah" ∧ With q.x .pra ∧
    q.x.meaning = .participant .instrument true ∧
    .cord ∈ q.x.facts ∧ .suspendingScales ∈ q.x.facts ∧
    (Gives q .ghan ∨ Gives q .ap)

-- coverage: 3.3.52 | exactBalance | Offer ghañ or ap on pra with grah for a cord suspending a balance regardless of the user.
-- reading: 3.3.52 | exactBalance | Kāśikā taking the merchants as indicative of the cord's function | Root, prefix, instrument reading and use of the cord | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactBalance : RuleExact "3.3.52" (select balanceTest [.ghan,.ap]) BalanceReading := by
  refine ⟨?_, ⟨propose (cord [.suspendingScales]) .ap, by decide⟩,
    ⟨propose (cord [.merchant]) .ghan, by decide⟩⟩
  intro q
  simp [two,balanceTest,BalanceReading,has,next_iff,and_assoc,or_assoc]

def reinTest (x : Input) :=
  x.key == "grah" && nextTo x .pra && x.meaning == .participant .instrument true &&
    has x .cord && has x .controllingTeam

def ReinReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "grah" ∧ With q.x .pra ∧
    q.x.meaning = .participant .instrument true ∧
    .cord ∈ q.x.facts ∧ .controllingTeam ∈ q.x.facts ∧
    (Gives q .ghan ∨ Gives q .ap)

-- coverage: 3.3.53 | exactRein | Offer ghañ or ap on pra with grah for a rein used to control harnessed animals.
-- reading: 3.3.53 | exactRein | Kāśikā and Nyāsa on raśmi as a rein with a ray of light excluded | Root, preverb sequence, instrument reading and function of the cord | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactRein : RuleExact "3.3.53" (select reinTest [.ghan,.ap]) ReinReading := by
  refine ⟨?_, ⟨propose (cord [.controllingTeam]) .ghan, by decide⟩,
    ⟨propose (cord [.suspendingScales]) .ap, by decide⟩⟩
  intro q
  simp [two,reinTest,ReinReading,has,next_iff,and_assoc,or_assoc]

def coveringTest (x : Input) :=
  x.key == "vṛñ" && nextTo x .pra && has x .wrap

def CoveringReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "vṛñ" ∧ With q.x .pra ∧ .wrap ∈ q.x.facts ∧
    (Gives q .ghan ∨ Gives q .ap)

-- coverage: 3.3.54 | exactCovering | Offer ghañ or ap with pra and vṛñ for a covering garment.
-- reading: 3.3.54 | exactCovering | Kāśikā with Nyāsa taking the śnu citation to exclude vṛṅ | Marked lexical root, preverb sequence, nominal reading and kind of covering | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactCovering : RuleExact "3.3.54" (select coveringTest [.ghan,.ap]) CoveringReading := by
  refine ⟨?_, ⟨propose (named (marked "vṛñ" "vṛ" [.pra] [.wrap]) .instrument) .ghan, by decide⟩,
    ⟨propose (named (marked "vṛṅ" "vṛ" [.pra] [.wrap]) .instrument) .ghan, by decide⟩⟩
  intro q
  simp [two,coveringTest,CoveringReading,has,next_iff,and_assoc,or_assoc]

def contemptTest (x : Input) :=
  x.key == "bhū" && nextTo x .pari && has x .disrespect

def ContemptReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "bhū" ∧ With q.x .pari ∧ .disrespect ∈ q.x.facts ∧
    (Gives q .ghan ∨ Gives q .ap)

-- coverage: 3.3.55 | exactContempt | Offer ghañ or ap from pari with bhū in contempt.
-- reading: 3.3.55 | exactContempt | Kāśikā on lack of respect with inherited optionality | Root, preverbs, nominal reading and disrespect sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactContempt : RuleExact "3.3.55" (select contemptTest [.ghan,.ap]) ContemptReading := by
  refine ⟨?_, ⟨propose (base "bhū" [.pari] [.disrespect]) .ap, by decide⟩,
    ⟨propose (base "bhū" [.pari]) .ghan, by decide⟩⟩
  intro q
  simp [two,contemptTest,ContemptReading,has,next_iff,and_assoc,or_assoc]

/-! ## Two competing sound classes

In the citation spelling ai and au are single diphthongs. Decomposing
their last printed character as i or u would give the wrong suffix.
We therefore check the boundary to the preceding character as well.
Length is retained in the analysis. The first rule takes i and ī.
The second takes long ṝ together with u and ū. Short ṛ is distinct,
as in kṛ versus kṝ. The lexical additions on fear etc. and the two
Vedic forms mentioned under 3.3.56 are separate proposals. For the
role of d and the long ū examples see
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.57.htm .
-/

def endsAt (x : Input) (c : Char) :=
  x.sounds.data.getLast? == some c &&
  (!['i','u'].contains c || x.sounds.data.dropLast.getLast? != some 'a')

def Ends (x : Input) (c : Char) :=
  ∃ cs, x.sounds.data = cs ++ [c] ∧
    ((c = 'i' ∨ c = 'u') → cs.getLast? ≠ some 'a')

theorem ends_iff (x : Input) (c : Char) : endsAt x c = true ↔ Ends x c := by
  unfold endsAt Ends
  by_cases h : x.sounds.data.getLast? = some c
  · obtain ⟨cs,e⟩ := List.getLast?_eq_some_iff.mp h
    by_cases k : c = 'i' ∨ c = 'u'
    · simp [e,k]
    · simp [e,k]
  · have he := mt List.getLast?_eq_some_iff.mpr h
    simp [h]
    intro cs eqn
    exact (he ⟨cs,eqn⟩).elim

def acEnding (x : Input) := endsAt x 'i' || endsAt x 'ī'

def AcReading (q : Query) :=
  Ordinary q.x ∧ (Ends q.x 'i' ∨ Ends q.x 'ī') ∧ Gives q .ac

-- coverage: 3.3.56 | exactAc | Select ac on roots ending in i or ī in the action and nonagent naming construction.
-- reading: 3.3.56 | exactAc | Kāśikā on ivarṇa as the default exception to ghañ, before the separate lexical additions | Unaccented root sounds in IAST, full preverbs and intended nominal meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactAc : RuleExact "3.3.56" (select acEnding [.ac]) AcReading := by
  refine ⟨?_, ⟨propose (base "ji") .ac, by decide⟩,
    ⟨propose (base "gai") .ac, by decide⟩⟩
  intro q
  simp [one,acEnding,ends_iff,AcReading]

def apEnding (x : Input) := ['ṝ','u','ū'].any (endsAt x)

def ApReading (q : Query) :=
  Ordinary q.x ∧ (Ends q.x 'ṝ' ∨ Ends q.x 'u' ∨ Ends q.x 'ū') ∧ Gives q .ap

-- coverage: 3.3.57 | exactAp | Give ap to a root ending in long ṝ or either u-vowel.
-- reading: 3.3.57 | exactAp | Kāśikā and Nyāsa on the distinct long ṝ and the savarṇa scope of u | Analyzed root spelling, preverb history and nominal meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactAp : RuleExact "3.3.57" (select apEnding [.ap]) ApReading := by
  refine ⟨?_, ⟨propose (marked "lūñ" "lū") .ap, by decide⟩,
    ⟨propose (base "kṛ") .ap, by decide⟩⟩
  intro q
  simp [one,apEnding,ends_iff,ApReading]

theorem charactersAloneDoNotSuffice :
    select acEnding [.ac] (propose (base "nī") .ac) = true ∧
    select apEnding [.ap] (propose (base "stu") .ap) = true ∧
    select apEnding [.ap] (propose (marked "kṝ.scatter" "kṝ") .ap) = true ∧
    select apEnding [.ap] (propose (base "nau") .ap) = false := by decide

/-! ## Lexical ap and its options

We keep nis in the preverb sequence of niś-ci. The identity of ap
matters even if ac would later yield the same unaccented string.
The two additions on vaś and raṇ and the proposed ka series do not
belong to the initial grant. Dṛṅ is the root of regard. See Nyāsa
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.58.htm .

For 3.3.64 Kāśikā expressly specifies the ni context. Bare svan
has its independent grant in 3.3.62. Kāśikā explicitly resumes the
bare alternative for kvaṇ and extends that rule to other preverbs in
the vīṇā context, as confirmed in Nyāsa under
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.65.htm .
-/

def specialApTest (x : Input) :=
  ["grah","vṛṅ","vṛñ","dṛṅ","gam"].contains x.key ||
    (x.key == "ci" && nextTo x .nis)

def SpecialApReading (q : Query) :=
  Ordinary q.x ∧ (q.x.key = "grah" ∨ q.x.key = "vṛṅ" ∨ q.x.key = "vṛñ" ∨
    q.x.key = "dṛṅ" ∨ q.x.key = "gam" ∨ (q.x.key = "ci" ∧ With q.x .nis)) ∧
    Gives q .ap

-- coverage: 3.3.58 | exactSpecialAp | Select ap for grah, both vṛ entries, dṛṅ, nis with ci, and gam.
-- reading: 3.3.58 | exactSpecialAp | Kāśikā and Nyāsa on the full lexical grant before independent competing rules | Marked lexical root, full preverb sequence including nis, nominal analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactSpecialAp : RuleExact "3.3.58" (select specialApTest [.ap]) SpecialApReading := by
  refine ⟨?_, ⟨propose (base "ci" [.nis]) .ap, by decide⟩,
    ⟨propose (base "ci" [.ni]) .ap, by decide⟩⟩
  intro q
  simp [one,specialApTest,SpecialApReading,has,next_iff,and_assoc,or_assoc]

def eatingTest (x : Input) :=
  x.key == "ad" && !x.preverbs.isEmpty

def EatingReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "ad" ∧ q.x.preverbs ≠ [] ∧
    Gives q .ap

-- coverage: 3.3.59 | exactEating | Give ap to ad with an upasarga.
-- reading: 3.3.59 | exactEating | Kāśikā on any prefixed ad before the extra ṇa alternative | Root, preverb sequence and nominal reading | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactEating : RuleExact "3.3.59" (select eatingTest [.ap]) EatingReading := by
  refine ⟨?_, ⟨propose (base "ad" [.vi]) .ap, by decide⟩,
    ⟨propose (base "ad") .ap, by decide⟩⟩
  intro q
  simp [one,eatingTest,EatingReading,has,next_iff,and_assoc,or_assoc]

def eatingNiTest (x : Input) :=
  x.key == "ad" && nextTo x .ni

def EatingNiReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "ad" ∧ With q.x .ni ∧
    (Gives q .na ∨ Gives q .ap)

-- coverage: 3.3.60 | exactEatingNi | With ni and ad retain ap and add ṇa.
-- reading: 3.3.60 | exactEatingNi | Kāśikā on ca carrying ap alongside ṇa | Verbal source, preverb sequence and nominal interpretation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactEatingNi : RuleExact "3.3.60" (select eatingNiTest [.na,.ap]) EatingNiReading := by
  refine ⟨?_, ⟨propose (base "ad" [.ni]) .na, by decide⟩,
    ⟨propose (base "ad" [.pra]) .na, by decide⟩⟩
  intro q
  simp [two,eatingNiTest,EatingNiReading,has,next_iff,and_assoc,or_assoc]

def pierceOrMutterTest (x : Input) :=
  ["vyadh","jap"].contains x.key && x.preverbs.isEmpty

def PierceOrMutterReading (q : Query) :=
  Ordinary q.x ∧ (q.x.key = "vyadh" ∨ q.x.key = "jap") ∧ q.x.preverbs = [] ∧
    Gives q .ap

-- coverage: 3.3.61 | exactPierceOrMutter | Give ap to bare vyadh and jap.
-- reading: 3.3.61 | exactPierceOrMutter | Kāśikā excluding prefixed uses of either root | Lexical root, ordered preverbs and nominal meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactPierceOrMutter : RuleExact "3.3.61" (select pierceOrMutterTest [.ap]) PierceOrMutterReading := by
  refine ⟨?_, ⟨propose (base "jap") .ap, by decide⟩,
    ⟨propose (base "vyadh" [.aa]) .ap, by decide⟩⟩
  intro q
  simp [one,pierceOrMutterTest,PierceOrMutterReading,has,next_iff,and_assoc,or_assoc]

def noiseOrLaughterTest (x : Input) :=
  ["svan","has"].contains x.key && x.preverbs.isEmpty

def NoiseOrLaughterReading (q : Query) :=
  Ordinary q.x ∧ (q.x.key = "svan" ∨ q.x.key = "has") ∧ q.x.preverbs = [] ∧
    (Gives q .ap ∨ Gives q .ghan)

-- coverage: 3.3.62 | exactNoiseOrLaughter | Allow ap or ghañ for unprefixed svan and has.
-- reading: 3.3.62 | exactNoiseOrLaughter | Kāśikā carrying anupasarge into the two optional formations | Root, ordered preverb analysis and intended nominal meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactNoiseOrLaughter : RuleExact "3.3.62" (select noiseOrLaughterTest [.ap,.ghan]) NoiseOrLaughterReading := by
  refine ⟨?_, ⟨propose (base "has") .ghan, by decide⟩,
    ⟨propose (base "has" [.pra]) .ap, by decide⟩⟩
  intro q
  simp [two,noiseOrLaughterTest,NoiseOrLaughterReading,has,next_iff,and_assoc,or_assoc]

def restraintTest (x : Input) :=
  x.key == "yam" && (x.preverbs.isEmpty ||
    [Preverb.sam,.upa,.ni,.vi].any (nextTo x))

def RestraintReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "yam" ∧
    (q.x.preverbs = [] ∨ With q.x .sam ∨ With q.x .upa ∨ With q.x .ni ∨ With q.x .vi) ∧
    (Gives q .ap ∨ Gives q .ghan)

-- coverage: 3.3.63 | exactRestraint | Allow ap and ghañ for yam alone or with sam, upa, ni or vi.
-- reading: 3.3.63 | exactRestraint | Kāśikā taking ca to include the unprefixed root | Root, complete preverb history and nominal meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactRestraint : RuleExact "3.3.63" (select restraintTest [.ap,.ghan]) RestraintReading := by
  refine ⟨?_, ⟨propose (base "yam") .ap, by decide⟩,
    ⟨propose (base "yam" [.pra]) .ap, by decide⟩⟩
  intro q
  simp [two,restraintTest,RestraintReading,has,next_iff,and_assoc,or_assoc]

def utteranceTest (x : Input) :=
  nextTo x .ni && ["gad","nad","paṭh","svan"].contains x.key

def UtteranceReading (q : Query) :=
  Ordinary q.x ∧ With q.x .ni ∧
    (q.x.key = "gad" ∨ q.x.key = "nad" ∨ q.x.key = "paṭh" ∨ q.x.key = "svan") ∧
    (Gives q .ap ∨ Gives q .ghan)

-- coverage: 3.3.64 | exactUtterance | Offer ap and ghañ for ni with gad, nad, paṭh or svan.
-- reading: 3.3.64 | exactUtterance | Kāśikā expressly taking ni as upapada for this four-root grant | Root, governing preverb, nominal interpretation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactUtterance : RuleExact "3.3.64" (select utteranceTest [.ap,.ghan]) UtteranceReading := by
  refine ⟨?_, ⟨propose (base "paṭh" [.ni]) .ap, by decide⟩,
    ⟨propose (base "paṭh") .ap, by decide⟩⟩
  intro q
  simp [two,utteranceTest,UtteranceReading,has,next_iff,and_assoc,or_assoc]

def luteTest (x : Input) :=
  x.key == "kvaṇ" && (x.preverbs.isEmpty || nextTo x .ni || has x .lute)

def LuteReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "kvaṇ" ∧
    (q.x.preverbs = [] ∨ With q.x .ni ∨ .lute ∈ q.x.facts) ∧
    (Gives q .ap ∨ Gives q .ghan)

-- coverage: 3.3.65 | exactLute | Allow either ap or ghañ with kvaṇ bare, with ni, or in the vīṇā context.
-- reading: 3.3.65 | exactLute | Kāśikā and Nyāsa extending the vīṇā case to other preverbs | Root, preverb history, nominal sense and instrument in context | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactLute : RuleExact "3.3.65" (select luteTest [.ap,.ghan]) LuteReading := by
  refine ⟨?_, ⟨propose (base "kvaṇ" [.pra] [.lute]) .ap, by decide⟩,
    ⟨propose (base "kvaṇ" [.ati]) .ap, by decide⟩⟩
  intro q
  simp [two,luteTest,LuteReading,has,next_iff,and_assoc,or_assoc]

/-! ## Compulsory ap and fixed forms

In the use of paṇ described under 3.3.66, a measured handful of
produce is tied together for trade. The root is paṇ of dealings and
praise. No particular vegetable is required. A nominal modifier of
mad, such as vidyā, does not count as an upasarga at 3.3.67.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.66.htm
-/

def bundleTest (x : Input) :=
  x.key == "paṇ" && [Feature.measure,.handful,.tied,.forTrade].all (has x)

def BundleReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "paṇ" ∧ .measure ∈ q.x.facts ∧
    .handful ∈ q.x.facts ∧ .tied ∈ q.x.facts ∧ .forTrade ∈ q.x.facts ∧
    Gives q .ap

-- coverage: 3.3.66 | exactBundle | Require ap with paṇ for a measured handful tied for trade.
-- reading: 3.3.66 | exactBundle | Kāśikā and Nyāsa on the particular commercial measure with nityam ending the option | Lexical root, nominal meaning, measured amount, packaging and purpose | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactBundle : RuleExact "3.3.66" (select bundleTest [.ap]) BundleReading := by
  refine ⟨?_, ⟨propose (named (base "paṇ" [] [.measure,.handful,.tied,.forTrade]) .object) .ap, by decide⟩,
    ⟨propose (named (base "paṇ" [] [.measure,.handful,.tied,.forTrade]) .object) .ghan, by decide⟩⟩
  intro q
  simp [one,bundleTest,BundleReading,has,next_iff,and_assoc,or_assoc]

def prideTest (x : Input) :=
  x.key == "mad" && x.preverbs.isEmpty

def PrideReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "mad" ∧ q.x.preverbs = [] ∧
    Gives q .ap

-- coverage: 3.3.67 | exactPride | Select ap for mad when the verb has no preverb.
-- reading: 3.3.67 | exactPride | Kāśikā on anupasarga with a nominal first member still possible | Lexical root, ordered upasargas and nominal sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactPride : RuleExact "3.3.67" (select prideTest [.ap]) PrideReading := by
  refine ⟨?_, ⟨propose (base "mad") .ap, by decide⟩,
    ⟨propose (base "mad" [.ud]) .ap, by decide⟩⟩
  intro q
  simp [one,prideTest,PrideReading,has,next_iff,and_assoc,or_assoc]

/- Nyāsa on 3.3.68 explains why the two fixed words matter. An
extra prefix would license unwanted combinations such as prasammada.
For both nipātanas here we check the complete lexical stem in
addition to the derivational record. Its citation uses mm in sammada.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.68.htm -/

structure Fixed where
  q : Query
  word : String

def joyBase (x : Input) :=
  x.key == "mad" && x.sounds == "mad" && has x .joy

def joy (f : Fixed) :=
  select joyBase [.ap] f.q &&
    [([Preverb.pra], "pramada"), ([.sam],"sammada")].contains
      (f.q.x.preverbs,f.word)

def JoyReading (f : Fixed) :=
  let q := f.q
  Ordinary q.x ∧ q.x.key = "mad" ∧ q.x.sounds = "mad" ∧ .joy ∈ q.x.facts ∧
    Gives q .ap ∧
    ((q.x.preverbs = [.pra] ∧ f.word = "pramada") ∨
      (q.x.preverbs = [.sam] ∧ f.word = "sammada"))

-- coverage: 3.3.68 | exactJoy | Derive exactly pramada and sammada with ap in the joy sense.
-- reading: 3.3.68 | exactJoy | Kāśikā and Nyāsa on nipātana excluding stacked prefixes | Root, sounds, complete preverb history, nominal meaning and proposed uninflected word | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactJoy : RuleExact "3.3.68" joy JoyReading := by
  refine ⟨?_, ⟨⟨propose (base "mad" [.sam] [.joy]) .ap,"sammada"⟩, by decide⟩,
    ⟨⟨propose (base "mad" [.pra,.sam] [.joy]) .ap,"prasammada"⟩, by decide⟩⟩
  intro q
  simp [joy,joyBase,JoyReading,one,has,and_assoc]

def herdTest (x : Input) :=
  x.key == "aj" && has x .animals &&
    ((nextTo x .sam && has x .gathering) || (nextTo x .ud && has x .driving))

def HerdReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "aj" ∧ .animals ∈ q.x.facts ∧
    ((With q.x .sam ∧ .gathering ∈ q.x.facts) ∨ (With q.x .ud ∧ .driving ∈ q.x.facts)) ∧
    Gives q .ap

-- coverage: 3.3.69 | exactHerd | Use ap for collecting animals with sam and aj or driving them with ud and aj.
-- reading: 3.3.69 | exactHerd | Kāśikā on the animal domain and respective readings of the two prefixed verbs | Root, nominal interpretation, actual preverb, subject matter and action | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactHerd : RuleExact "3.3.69" (select herdTest [.ap]) HerdReading := by
  refine ⟨?_, ⟨propose (base "aj" [.sam] [.animals,.gathering]) .ap, by decide⟩,
    ⟨propose (base "aj" [.sam] [.gathering]) .ap, by decide⟩⟩
  intro q
  simp [one,herdTest,HerdReading,has,next_iff,and_assoc,or_assoc]

/- 3.3.70 follows the fixed-word analysis from grah. The point of
this nipātana is l for r in glaha, with the ap already available by
3.3.58. The alternative analysis with an independent root glah is
different. See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.70.htm . -/

def liquid (x : Input) := String.mk (x.sounds.data.map (fun c => if c = 'r' then 'l' else c))

def stake (f : Fixed) :=
  applyTo (fun x => nominal x.meaning && x.key == "grah" && x.sounds == "grah" &&
    x.preverbs.isEmpty && has x .dice) liquid [.ap] f.q &&
    f.word == f.q.result.host ++ "a"

def StakeReading (f : Fixed) :=
  let q := f.q
  Ordinary q.x ∧ q.x.key = "grah" ∧ q.x.sounds = "grah" ∧ q.x.preverbs = [] ∧
    .dice ∈ q.x.facts ∧ Result q "glah" .ap ∧ f.word = "glaha"

private def dice := named (base "grah" [] [.dice]) .object

-- coverage: 3.3.70 | exactStake | Realize glaha at dice with l replacing r in grah while retaining ap.
-- reading: 3.3.70 | exactStake | Kāśikā with Nyāsa on the specific liquid substitution in the fixed stem | Lexical source, preverb history, nominal sense, dice context and complete proposed stem | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactStake : RuleExact "3.3.70" stake StakeReading := by
  refine ⟨?_, ⟨⟨⟨dice,[],"glah",.ap⟩,"glaha"⟩, by decide⟩,
    ⟨⟨⟨dice,[],"grah",.ap⟩,"graha"⟩, by decide⟩⟩
  intro q
  have h (x : Input) (e : x.sounds = "grah") : liquid x = "glah" := by
    unfold liquid
    rw [e]
    rfl
  simp +contextual [stake,apply_iff,nominal_iff,StakeReading,has,and_assoc,h,Result]

/- The first approach for conception is the prajana reading of the
Kāśikā. The upa of upasara is an example. The text sets a condition
on sense, without specifying a compulsory preverb.
https://sanskritvidya.com/panini/3/3/71 -/

def conceptionTest (x : Input) :=
  x.key == "sṛ" && has x .first && has x .conception

def ConceptionReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "sṛ" ∧ .first ∈ q.x.facts ∧ .conception ∈ q.x.facts ∧
    Gives q .ap

-- coverage: 3.3.71 | exactConception | Grant ap to sṛ for the first approach for conception.
-- reading: 3.3.71 | exactConception | Kāśikā's first-conception reading including the upasara example | Root, preverb history, nominal sense, purpose and whether the approach is the first | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactConception : RuleExact "3.3.71" (select conceptionTest [.ap]) ConceptionReading := by
  refine ⟨?_, ⟨propose (base "sṛ" [.upa] [.animals,.first,.conception]) .ap, by decide⟩,
    ⟨propose (base "sṛ" [.upa] [.animals,.conception]) .ap, by decide⟩⟩
  intro q
  simp [one,conceptionTest,ConceptionReading,has,next_iff,and_assoc,or_assoc]

/-! ## The call

For hveñ with initial hv we show the vocalization itself. In the
prepared hvā or citation hve representation the replacement is u
for v. We include the coalescence under 6.1.108, yielding hu with
ap, before the guṇa and av steps accounting for hava. This keeps
the lexical source distinct from hu, which can yield the same sounds.
https://sanskritvidya.com/panini/3/3/72
-/

def callContext (x : Input) :=
  nominal x.meaning && x.key == "hveñ" && ["hve","hvā"].contains x.sounds &&
    [Preverb.ni,.abhi,.upa,.vi].any (nextTo x)

def vocalize (x : Input) :=
  x.sounds.data.map fun c => if c = 'v' then 'u' else c

def coalesce (x : Input) := String.mk (vocalize x).dropLast

def calling := applyTo callContext coalesce [.ap]

def CallingReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "hveñ" ∧ (q.x.sounds = "hve" ∨ q.x.sounds = "hvā") ∧
    (With q.x .ni ∨ With q.x .abhi ∨ With q.x .upa ∨ With q.x .vi) ∧ Result q "hu" .ap

theorem callChange (x : Input) (h : x.sounds = "hve" ∨ x.sounds = "hvā") :
    (vocalize x = ['h','u','e'] ∨ vocalize x = ['h','u','ā']) ∧ coalesce x = "hu" := by
  unfold coalesce vocalize
  rcases h with h|h <;> rw [h]
  · exact ⟨.inl rfl,rfl⟩
  · exact ⟨.inr rfl,rfl⟩

private def invite := marked "hveñ" "hvā" [.upa]

-- coverage: 3.3.72 | exactCall | Attach ap after ni, abhi, upa or vi and vocalize the calling root to hu.
-- reading: 3.3.72 | exactCall | Kāśikā and Nyāsa on hvayati including the adjacent vowel resolution under 6.1.108 | Root and sound representation, governed preverb, intended nominal sense and proposed host | https://sanskritvidya.com/panini/3/3/72
theorem exactCall : RuleExact "3.3.72" calling CallingReading := by
  refine ⟨?_, ⟨⟨invite,[.upa],"hu",.ap⟩, by decide⟩,
    ⟨⟨invite,[.upa],"hvā",.ap⟩, by decide⟩⟩
  intro q
  have h (e : q.x.sounds = "hve" ∨ q.x.sounds = "hvā") := (callChange q.x e).2
  simp +contextual [calling,callContext,apply_iff,nominal_iff,CallingReading,next_iff,and_assoc,h]

/-! ## Comparing grants on a shared input

Nyāsa on 3.3.58 expressly preserves the accessible-taking exception
even under nis. The selector below compares 3.3.40, 3.3.58 and
3.3.56 alone. It asks whether an exception applies to the input
before checking the proposed output, preventing fall-through when
an incorrect output is proposed.
-/

def compareCi (q : Query) :=
  if select gatherTest [.ghan] (propose q.x .ghan) then select gatherTest [.ghan] q
  else if select specialApTest [.ap] (propose q.x .ap) then select specialApTest [.ap] q
  else select acEnding [.ac] q

local instance (x : Input) (p : Preverb) : Decidable (With x p) :=
  decidable_of_iff (nextTo x p = true) (next_iff x p)

theorem ciPriority (q : Query) (root : q.x.key = "ci") (i : Ends q.x 'i')
    (role : Ordinary q.x) :
    compareCi q = true ↔
      if .nearby ∈ q.x.facts ∧ .theft ∉ q.x.facts then Gives q .ghan
      else if With q.x .nis then Gives q .ap else Gives q .ac := by
  have gh : select gatherTest [.ghan] (propose q.x .ghan) = true ↔
      .nearby ∈ q.x.facts ∧ .theft ∉ q.x.facts := by
    simp [exactGather.iff_spec,GatherReading,propose,Gives,Result,role,root]
  have ap : select specialApTest [.ap] (propose q.x .ap) = true ↔ With q.x .nis := by
    simp [exactSpecialAp.iff_spec,SpecialApReading,propose,Gives,Result,role,root]
  unfold compareCi
  split
  · rename_i h
    simp [gh.mp h,exactGather.iff_spec,GatherReading,role,root]
  · rename_i h
    rw [if_neg (mt gh.mpr h)]
    split
    · rename_i k
      simp [ap.mp k,exactSpecialAp.iff_spec,SpecialApReading,role,root]
    · rename_i k
      simp [mt ap.mpr k,exactAc.iff_spec,AcReading,role,i]

theorem ciContrasts :
    compareCi (propose (base "ci" [.nis] [.nearby]) .ghan) = true ∧
    compareCi (propose (base "ci" [.nis] [.nearby]) .ap) = false ∧
    compareCi (propose (base "ci" [.nis] [.nearby,.theft]) .ap) = true ∧
    compareCi (propose (base "ci" [] [.nearby,.theft]) .ac) = true := by decide

theorem occupationIrrelevant (q : Query) :
    select balanceTest [.ghan,.ap] {q with x.facts := .merchant :: q.x.facts} = true ↔
    select balanceTest [.ghan,.ap] q = true := by
  simp [exactBalance.iff_spec,BalanceReading,Gives,Result,With,Ordinary]

theorem joySinglePrefix (f : Fixed) (h : joy f = true) :
    f.q.result.preverbs.length = 1 := by
  obtain ⟨_,_,_,_,⟨e,_,_⟩,hh⟩ := exactJoy.iff_spec f |>.mp h
  rcases hh with ⟨a,_⟩ | ⟨a,_⟩ <;> simp [e,a]

end Panini.Certified.ActionNouns
