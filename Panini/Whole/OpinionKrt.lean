import Panini.Certified.RecurringActs
import Panini.Certified.ClassMarkers
import Panini.Certified.RootFormation
import Panini.Certified.CompoundPitch
import Panini.Certified.FinalAccent
import Panini.Derivation.Habitual
import Panini.Whole.PitchWitness

/-!
# Can one hear the type of comparison in a ṇini compound?

Habitual.animal_comparison gives two spellings and tests whether the
first member receives an accent. Here the comparison itself must be
supported by a directed, action-specific relation. We also include
khara with nad. Recover the actual second-member pitch when the special
rule fails, inflect, then scan the four vowels of the resulting word.
HabitWitness treats repeated actions and NightWord treats judgments.

Kāśikā 3.2.79 contrasts a comparison of agents with a literal camel
and comparison of objects. The locative in the prescription identifies
the standard, nominative in the paraphrase. We assume a nonfinite
tatpuruṣa with ordinary internal suP loss after designation.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.79.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.92.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.19.htm

Kāśikā and Nyāsa 6.2.80 separate roots denoting sound in themselves
from pra + īkṣ. Nyāsa identifies nad and specifies kṛt pitch for the
wolf examples. In Puṣpā under 6.2.80 compare the marks in uṣṭrakrośī,
kharanādī and vṛkaprekṣī. The other pairings below are predictions.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.80.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
The narrower comparison provision displaces retention of the kṛt's
own pitch only for a sound root. The surviving i bears the affix high
before that displacement. Ṇ is the retroflex marker, the dental n
remains audible in the stem. Neither is a dental n marker.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.139.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.3.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.197.htm

Take lexical nad after initial normalization. Use the marked grade
of its short a, the two existing Habitual grades and the masculine
nonvocative nominative singular at pause from Possessor.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.13.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.7.htm

One connected word on the distinct reading. Use the common school
and the ordering of RecitedAccent for dependent svarita, subsequent
level vowels and the extra low before a high. These surface labels
are derived predictions. No further context, stylistic alternatives,
other kṛts, habit, vow, homonymous roots or general parsing.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.66.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.39.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.40.htm
-/

namespace Panini.Whole.OpinionKrt
open Batch Certified Derivation
open Habitual (Suffix iast)
open B132 (Pattern)

inductive Animal where
  | camel | ass | wolf
  deriving DecidableEq

inductive Act where
  | cry | bray | look
  deriving DecidableEq

def Animal.slp : Animal → String
  | .camel => "uzwra" | .ass => "Kara" | .wolf => "vfka"

def Animal.name : Animal → String
  | .camel => "uṣṭra" | .ass => "khara" | .wolf => "vṛka"

def Act.root : Act → String
  | .cry => "kruS" | .bray => "nad" | .look => "Ikz"

def Act.prefixes (r : Act) : List String := if r = .look then ["pra"] else []

/-- Entity indices in similes and word occurrences in links are
separate. A comparison of the same pair for a different action does
not establish the required sense. The nominal denotes a kind. -/
structure Input where
  animal : Animal
  act : Act
  actor : Nat
  standard : Nat
  role : B043.Role
  similes : List (Act × Nat × Nat)
  nominal : Nat
  predicate : Nat
  links : List (Nat × Nat)

def frame (x : Input) : RecurringActs.Frame :=
  {root := iast x.act.root, intervening := x.act.prefixes,
   u := .nominal x.animal.name x.role .kind,
   actor := x.actor, nominalId := x.standard,
   similarTo := (x.similes.filter fun e => e.1 == x.act).map Prod.snd}

def proposal (x : Input) := RecurringActs.attach (frame x) "ṇini"

def Comparison (x : Input) :=
  x.role = .agent ∧ (x.act,x.actor,x.standard) ∈ x.similes

theorem grant_iff (x : Input) :
    RecurringActs.comparison (proposal x) = true ↔ Comparison x := by
  have take : RecurringActs.Takes (proposal x) "ṇini" :=
    ⟨_,rfl,(RecurringActs.formation_iff ..).mpr rfl⟩
  have member : (x.actor,x.standard) ∈ (frame x).similarTo ↔
      (x.act,x.actor,x.standard) ∈ x.similes := by
    simp [frame,List.mem_map,List.mem_filter,Prod.exists]
  have linked : RecurringActs.Linked (frame x) .agent ↔ x.role = .agent := by
    simp [RecurringActs.Linked,frame]
  have agent : RecurringActs.Agent (frame x) := rfl
  have e : (proposal x).f = frame x := rfl
  rw [RecurringActs.exactComparison.iff_spec,RecurringActs.ComparisonSpec]
  simp only [e,agent,linked,take,true_and,and_true]
  exact and_congr_right fun _ => member

def mention (x : Input) : ClassMarkers.Environment :=
  let w : ClassMarkers.Word := ⟨x.nominal,x.animal.name,.first⟩
  ⟨⟨3,2,79⟩,x.predicate,[⟨.seventh,if RecurringActs.comparison (proposal x) then [w]
    else []⟩],x.links,("upapada",w)⟩

def eligible (x : Input) :=
  x.nominal != x.predicate && ClassMarkers.designate (mention x)

def Domain (x : Input) :=
  x.nominal ≠ x.predicate ∧ (x.nominal,x.predicate) ∈ x.links ∧ Comparison x

-- connects: Panini.Certified.RecurringActs | Panini.Certified.ClassMarkers | eligible_iff | The direction and action of the comparison determine which nominal occurrence can be designated by the locative term.
theorem eligible_iff (x : Input) : eligible x = true ↔ Domain x := by
  have scope : Obligation.AfterHeading ⟨3,2,79⟩ := (Obligation.inScope_iff _).mp rfl
  by_cases h : Comparison x <;>
    simp [eligible,ClassMarkers.exactUpapada.iff_spec,ClassMarkers.Designate,
      mention,scope,grant_iff,Domain,h]

/-- The marked history is kept separate from the visible ending. -/
structure Base where
  animal : Animal
  act : Act
  suffix : Suffix
  deriving DecidableEq

def authorized (x : Input) : Base := ⟨x.animal,x.act,.nini⟩

def readSuffix (d : RecurringActs.Decision) : Option Suffix :=
  match d with
  | .grant ps =>
    match ps.getLast? with
    | some (.krt "ṇini") => some .nini
    | some (.krt "khaś") => some .khash
    | _ => none
  | _ => none

theorem extracted (x : Input) : readSuffix (proposal x).out = some .nini := by
  cases h : x.act <;>
    simp [readSuffix,proposal,RecurringActs.attach,RecurringActs.attachAs,
      RecurringActs.build,frame,h,Act.prefixes]

def prepare (x : Input) :=
  if eligible x then
    (readSuffix (proposal x).out).toList.map fun a =>
      ((proposal x).out,Base.mk x.animal x.act a)
  else []

def formation : Pass Input RecurringActs.Decision Base where
  accepts := Domain
  allows x d s := Domain x ∧ d = (proposal x).out ∧ s = authorized x
  run := prepare
  checked := by
    intro x d s
    rw [prepare,extracted,List.mem_ite_nil_right,eligible_iff]
    change Domain x ∧ (d,s) ∈ [((proposal x).out,authorized x)] ↔ _
    rw [List.mem_singleton,Prod.mk.injEq]
  progress := by
    intro x
    exact ⟨fun h => ⟨_,_,h,rfl,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

def grade (s : Base) : String :=
  match s.act with
  | .cry => Habitual.before .cry
  | .look => Habitual.before .look
  | .bray => String.mk (B170.strengthen
      (.ordinary (if Habitual.nit s.suffix then .nit else .plain)) s.act.root.toList)

def radical : Act → String
  | .cry => "kroS" | .bray => "nAd" | .look => "prekz"

-- connects: Panini.Derivation.Habitual | Panini.Batch.B170 | grade_eq | The marker on the comparison derivative strengthens nad while the other two roots use the earlier internal vowel and preverb treatments.
theorem grade_eq (n : Animal) (r : Act) :
    grade ⟨n,r,.nini⟩ = radical r := by
  cases r with
  | cry => exact Habitual.vowel_grades .cry
  | look => exact Habitual.vowel_grades .look
  | bray =>
    have h := (Habitual.marker_effects .nini).2.2.1.mpr rfl
    simp only [grade,h,if_true]
    exact congrArg String.mk (B170.marked_penultimate ['n'] 'd' .nit (.inr rfl) rfl)

def ending (a : Suffix) : RootFormation.Accent :=
  ⟨(Habitual.overt a).filterMap fun
    | .v .i .. => some (.vowel 'i')
    | .v .a .. => some (.vowel 'a')
    | .c (.stop .dental .nasal) => some (.consonant 'n')
    | _ => none, false, false⟩

def inHigh (a : Suffix) :=
  RootFormation.run (RootFormation.marked .udatta)
    ⟨ending a,[(.vowel 'i',some .udatta),(.consonant 'n',none)]⟩

-- connects: Panini.Derivation.Habitual | Panini.Certified.RootFormation | ordinary_high | Verify the initial affix high on the two surviving phones and exclude the unrelated khaś residue.
theorem ordinary_high (a : Suffix) : inHigh a = true ↔ a = .nini := by
  rw [inHigh,RootFormation.exactAcute.iff_spec,RootFormation.acuteReading,
    ← RootFormation.mark_iff]
  simp only [ending,(Habitual.marker_effects a).1]
  cases a <;> decide

/-! The same two members yield the competing primary contours. Only
right lexical pitch is copied. Inactive pitches are filled with low.
The first member and the graded radical have two and one vowels,
respectively, in this lexicon. -/

def prior (s : Base) : FinalAccent.Frame :=
  {left := ⟨s.animal.name,{lexical := .low},
       List.replicate (B132.nuclei s.animal.slp - 1) {lexical := .low}⟩,
   right := ⟨iast (grade s) ++ "in",{lexical := .low},
       [{lexical := if inHigh s.suffix then .high else .low}]⟩,
   kind := .tatpurusa, upapada := true,
   comparison := .firstStandard, rightPreverbs := s.act.prefixes,
   rightAffix := if s.suffix = .nini then some (.other "ṇini") else none}

def boundary (s : Base) : CompoundPitch.Boundary :=
  let b := prior s
  let slot (u : FinalAccent.Slot) : CompoundPitch.Beat :=
    let p := if u.lexical = .high then CompoundPitch.Pitch.high else .low
    ⟨p,p⟩
  {x := ⟨b.left.key,slot b.left.first,b.left.rest.map slot⟩,
   y := ⟨b.right.key,slot b.right.first,b.right.rest.map slot⟩,
   secondAffix := if b.rightAffix = some (.other "ṇini") then .nin else .none,
   link := if b.comparison = .firstStandard then .firstModel else .other,
   preverbs := b.rightPreverbs, root := iast s.act.root,
   bareSoundMeaning := B138.soundRoot s.act.root}

def special (s : Base) :=
  CompoundPitch.applyPitch .initial false CompoundPitch.comparedNin
    ⟨boundary s,CompoundPitch.score (boundary s) .initial⟩

def preserve (s : Base) :=
  FinalAccent.run .natural FinalAccent.derivative ⟨prior s,FinalAccent.score (prior s) .natural⟩

def Sound (r : Act) := r = .cry ∨ r = .bray

-- connects: Panini.Certified.CompoundPitch | Panini.Certified.FinalAccent | competing | Both proposals are live for kruś and nad. Only the ordinary kṛt contour is available with pra and īkṣ.
theorem competing (s : Base) :
    (special s = true ↔ s.suffix = .nini ∧ Sound s.act) ∧
    (preserve s = true ↔ s.suffix = .nini) := by
  have sound : B138.soundRoot s.act.root = true ↔ Sound s.act := by
    cases s.act <;> simp [Act.root,Sound,B138.soundRoot]
  constructor
  · rw [special,CompoundPitch.exactSound.iff_spec,CompoundPitch.Assign,
      CompoundPitch.realizes_iff]
    cases h : s.suffix <;> simp [boundary,prior,h,sound]
  · rw [preserve,FinalAccent.exactDerivative.iff_spec,FinalAccent.Assign,
      FinalAccent.pattern_iff]
    cases h : s.suffix <;> simp [FinalAccent.Connected,prior,h]

def primary (s : Base) : Pattern :=
  if special s then
    (CompoundPitch.score (boundary s) .initial).map fun
      | .high => .udatta | .low => .low | .svarita => .svarita
  else if preserve s then
    (FinalAccent.score (prior s) .natural).map fun
      | .high => .udatta | .low => .low | .svarita => .svarita
  else []

def first : Pattern := [.udatta,.low,.low,.low]
def last : Pattern := [.low,.low,.low,.udatta]
def target (r : Act) := if r = .look then last else first

theorem priority (n : Animal) (r : Act) :
    primary ⟨n,r,.nini⟩ = target r := by
  let s : Base := ⟨n,r,.nini⟩
  have p := (competing s).2.mpr rfl
  have h := (competing s).1
  have a := (ordinary_high .nini).mpr rfl
  change primary s = _
  simp only [primary,h,p,if_true]
  cases r <;> cases n <;>
    simp only [s,Sound,reduceCtorEq,or_false,or_true,true_and,if_true,if_false,
      FinalAccent.score,prior,a] <;> rfl

/-! Inflection and the common-school scan. The left and radical are
still SLP1. Possessor supplies the sole non-SLP1 letter, final ī.
The parser checks alignment with the entire pronounced word. -/

structure Output where
  text : String
  tones : List B006.Surface
  deriving DecidableEq

def say (mixed : String) (p : Pattern) : List (Pattern × Output) :=
  let code := String.mk (mixed.toList.map fun c => if c = 'ī' then 'I' else c)
  (RecitedAccent.parse .other code p).toList.map fun vs =>
    (p,⟨iast mixed,PitchWitness.track .common vs⟩)

def speak (s : Base) : List (Pattern × Output) :=
  if s.suffix = .nini then
    ((Possessor.Stem.ini (s.animal.slp ++ grade s)).nominatives .sg).flatMap
      fun w => say w (primary s)
  else []

def highStart : List B006.Surface :=
  [.keep .udatta,.keep .svarita,.level,.level]

def highEnd : List B006.Surface :=
  [.keep .anudatta,.keep .anudatta,.sannatara,.keep .udatta]

def spelling (n : Animal) (r : Act) :=
  n.name ++ match r with
    | .cry => "krośī" | .bray => "nādī" | .look => "prekṣī"

def result (n : Animal) (r : Act) : Output :=
  ⟨spelling n r,if r = .look then highEnd else highStart⟩

-- connects: Panini.Derivation.RecitedAccent | Panini.Whole.PitchWitness | scanned | Parse the long vowel of the inflected output in its primary contour and scan for dependent pitch and subsequent leveling.
theorem scanned (n : Animal) (r : Act) :
    say (n.slp ++ radical r ++ "ī") (target r) = [(target r,result n r)] := by
  cases n <;> cases r <;> decide +kernel

-- connects: Panini.Derivation.Possessor | Panini.Certified.CompoundPitch | surface | The winner at the compound boundary determines whether the final ī of the singular receives the preserved high or falls in the level run.
theorem surface (n : Animal) (r : Act) :
    speak ⟨n,r,.nini⟩ = [(target r,result n r)] := by
  rw [speak,if_pos rfl,grade_eq,priority,(Possessor.in_nominatives _ .sg).2.2]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,scanned]

def finish : Pass Base Pattern Output where
  accepts s := s.suffix = .nini
  allows s p w := s.suffix = .nini ∧ p = target s.act ∧ w = result s.animal s.act
  run := speak
  checked := by
    rintro ⟨n,r,a⟩ p w
    cases a with
    | nini => simp [surface]
    | khash => simp [speak]
  progress := by
    intro s
    exact ⟨fun h => ⟨_,_,h,rfl,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

theorem feeds : formation.Feeds finish := by
  rintro x _ _ ⟨_,_,rfl⟩
  rfl

def grammar := formation.chain finish feeds

theorem path_iff (x : Input) (d : RecurringActs.Decision) (s : Base)
    (p : Pattern) (w : Output) :
    ((d,s,p),w) ∈ grammar.run x ↔
      Domain x ∧ d = (proposal x).out ∧ s = authorized x ∧
      p = target x.act ∧ w = result x.animal x.act := by
  rw [grammar.checked]
  constructor
  · rintro ⟨⟨g,h,rfl⟩,_,t,e⟩
    exact ⟨g,h,rfl,t,e⟩
  · rintro ⟨g,h,rfl,t,e⟩
    exact ⟨⟨g,h,rfl⟩,rfl,t,e⟩

/-- Criterion on the supplied discourse, IAST form and spoken tones
alone. No intermediate suffix, pitch slot or recitation is an input. -/
def Reading (x : Input) (w : Output) :=
  Domain x ∧ w.text = spelling x.animal x.act ∧
    ((Sound x.act ∧ w.tones = highStart) ∨ (x.act = .look ∧ w.tones = highEnd))

-- connects: Panini.Certified.RecurringActs | Panini.Certified.CompoundPitch | sound_complete | A directed comparison licenses the derivative, while the meaning of its unprefixed root governs whether the first member can carry the peak.
-- connects: Panini.Certified.FinalAccent | Panini.Whole.PitchWitness | sound_complete | The retained second-member high produces a preceding extra low, and displacement yields a dependent fall followed by two level vowels.
theorem sound_complete (x : Input) (w : Output) :
    w ∈ grammar.outputs x ↔ Reading x w := by
  have criterion : Reading x w ↔ Domain x ∧ w = result x.animal x.act := by
    cases w
    cases h : x.act <;> simp [Reading,h,Sound,result]
  rw [criterion,grammar.realizes]
  constructor
  · rintro ⟨⟨d,s,p⟩,run⟩
    obtain ⟨g,_,_,_,e⟩ := (path_iff ..).mp ((grammar.checked ..).mpr run)
    exact ⟨g,e⟩
  · rintro ⟨g,rfl⟩
    exact ⟨((proposal x).out,authorized x,target x.act),
      (grammar.checked ..).mp ((path_iff ..).mpr ⟨g,rfl,rfl,rfl,rfl⟩)⟩

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

theorem continues {x : Input} {d : RecurringActs.Decision} {s : Base}
    (h : (d,s) ∈ formation.run x) : ∃ p w, ((d,s,p),w) ∈ grammar.run x :=
  formation.continues finish feeds h

/-- All evidence scans consume finite lists. The only stem has four
vowels and one nominative, with no recursive re-entry after chanting. -/
theorem bounded (x : Input) : (grammar.outputs x).length ≤ 1 := by
  rw [grammar,Pass.outputs_chain]
  change (((prepare x).map Prod.snd).flatMap finish.outputs).length ≤ 1
  rw [prepare,extracted]
  split
  · change ((speak ⟨x.animal,x.act,.nini⟩).map Prod.snd ++ []).length ≤ 1
    rw [surface]
    exact Nat.le_refl _
  · exact Nat.zero_le _

/-- The second-vowel fall recovers intrinsic sound meaning even when
the noun and the word's spelling are hidden. It cannot distinguish
crying from braying. -/
theorem recover {x : Input} {w : Output} (h : w ∈ grammar.outputs x) :
    (w.tones[1]? = some (.keep .svarita) ↔ Sound x.act) ∧
    (w.tones[2]? = some .sannatara ↔ x.act = .look) := by
  obtain ⟨_,_,⟨s,t⟩|⟨e,t⟩⟩ := (sound_complete _ _).mp h
  · rcases s with e|e <;> rw [t,e] <;> simp [Sound,highStart]
  · rw [t,e]
    simp [Sound,highEnd]

def sample (n : Animal) (r : Act) : Input :=
  ⟨n,r,11,3,.agent,[(r,11,3)],5,8,[(5,8)]⟩

/-- The three forms and primary pitch placements in Kāśikā 6.2.80.
The first two share their contour, despite distinct grades. -/
theorem witnesses :
    grammar.outputs (sample .camel .cry) = [⟨"uṣṭrakrośī",highStart⟩] ∧
    grammar.outputs (sample .ass .bray) = [⟨"kharanādī",highStart⟩] ∧
    grammar.outputs (sample .wolf .look) = [⟨"vṛkaprekṣī",highEnd⟩] := by
  decide +kernel

/-- Keep the same wolf and vary the verb. The first pairing is a
prediction. A comparison in the reverse direction, of objects, or
only for a different action cannot justify this step. -/
theorem controls :
    grammar.outputs (sample .wolf .cry) = [⟨"vṛkakrośī",highStart⟩] ∧
    grammar.outputs {sample .wolf .cry with similes := [(.cry,3,11)]} = [] ∧
    grammar.outputs {sample .camel .cry with role := .object} = [] ∧
    grammar.outputs {sample .camel .cry with similes := []} = [] ∧
    grammar.outputs {sample .wolf .look with similes := [(.cry,11,3)]} = [] ∧
    grammar.outputs {sample .ass .bray with links := [(8,5)]} = [] ∧
    (⟨"vṛkaprekṣī",highStart⟩ : Output) ∉ grammar.outputs (sample .wolf .look) ∧
    (⟨"kharanadī",highStart⟩ : Output) ∉ grammar.outputs (sample .ass .bray) := by
  decide +kernel

end Panini.Whole.OpinionKrt
