import Panini.Whole.CapacityTumun
import Panini.Certified.Mood
import Panini.Certified.FinalConsonants
import Panini.Certified.ConsonantChoice

/-!
# The infinitive of nah ‘bind’ as the content of a wish

CapacityTumun reads the markers of tumun but its word grammar is for
bhuj and pac under 3.4.65–66. HardenStem treats dah, duh and druh at a
pada edge. Here the h is internal. Its right neighbour has to survive
the iṭ decision, and the new dh has to remain aspirated long enough to
change that neighbour.

Kāśikā on 3.3.158 requires a single wish predicate linked to the action
and its actor. We project only its infinitive branch. The other moods,
including 3.3.159, are outside this question.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.158.htm

We take normalized nah in the binding sense, with the teaching accent
from the h-final aniṭ list (sixth in Kāśikā 7.2.10). The lexical
prohibition defeats the ordinary offer for a val-initial ārdhadhātuka.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.10.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm

Kāśikā on 8.2.34 attests naddhum. Bālamanoramā explains the exception
to ḍh. Tattvabodhinī explains why d alone would fail to trigger 8.2.40.
The last step reads the dental after its change, as in the Nyāsa on
8.4.53. The combination with a particular wish is our prediction.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.34.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.40.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.53.htm

Scope is unprefixed classical nah, no other iṭ override, unchanged short
a, no accent output, optional doubling or external sandhi. Event links
and governor analyses are given. The internal junction lemma permits
arbitrary frozen tails after t/th. It grants no further suffixes. SLP1
D and Q stand for dh and ḍh. The final query uses unaccented IAST.
-/

namespace Panini.Whole.EndNah
open Certified Grammar
open Batch.B187 (Joint)
open FinalConsonants (test hActions hSpec jhalAfter dentalActions)

abbrev Text := List Char

structure Request where
  event : Nat
  actor : Nat
  governors : List Mood.Governor

def Eligible (q : Request) :=
  ∃ g ∈ q.governors, g.base = .wishVerb ∧ g.content = q.event ∧ g.actor = q.actor

def select (q : Request) (a : Mood.Affix) :=
  q.governors.any fun g =>
    Mood.run .direct Mood.sharedWish (Mood.single .tumun)
      {proposed := a, actor := q.actor, event := q.event, governor := some g}

theorem select_iff (q : Request) (a : Mood.Affix) :
    select q a = true ↔ Eligible q ∧ a = .tumun := by
  simp [select, List.any_eq_true, Mood.exactInfinitive.iff_spec, Mood.Infinitive,
    Mood.Verb, Mood.Common, Mood.Governs, Eligible, exists_and_right, and_assoc]
  constructor
  · rintro ⟨g,m,b,c,s,rfl⟩
    exact ⟨⟨g,m,b,c,s⟩,rfl⟩
  · rintro ⟨⟨g,m,b,c,s⟩,rfl⟩
    exact ⟨g,m,b,c,s,rfl⟩

/-- Both tests have the same marker-free suffix, including its final m. -/
def offer : AugmentChoices.Query :=
  {root := "nah", onset := CapacityTumun.visible.toList.headD ' ',
   tail := CapacityTumun.visible.toList.tail, out := 'i' :: CapacityTumun.visible.toList,
   category := if CapacityTumun.ardha then .ardha else .other}

def refusal (tone : AugmentBans.Accent) :=
  AugmentBans.trial
    {root := .lex "nah", host := "nah", affix := .krt "tumun",
     suffix := CapacityTumun.visible, kit := CapacityTumun.signs.contains 'k',
     citation := some ⟨[.c "n"], .a, ["h"], tone⟩}

def effective (tone : AugmentBans.Accent) : Text :=
  if AugmentChoices.defaultRun offer && !AugmentBans.run AugmentBans.low (refusal tone)
  then offer.out else CapacityTumun.visible.toList

-- connects: Panini.Whole.CapacityTumun | Panini.Certified.AugmentChoices | proposed | The surviving t and nonpersonal class of tumun actually support the general iṭ proposal.
theorem proposed : AugmentChoices.defaultRun offer = true := by
  obtain ⟨_,_,_,_,_,v,c⟩ := CapacityTumun.suffix_read
  have a : CapacityTumun.ardha = true :=
    (Absolutives.exactRemainder.iff_spec _).mpr c
  rw [AugmentChoices.exactDefault.iff_spec]
  unfold offer
  rw [a,v]
  exact ⟨⟨rfl,rfl,by change AugmentChoices.Val 't'; unfold AugmentChoices.Val; decide⟩,rfl⟩

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.AugmentBans | priority | Only the citation with low a suppresses the available iṭ and preserves the dental onset.
theorem priority (tone : AugmentBans.Accent) :
    effective tone = if tone = .low then ['t','u','m'] else ['i','t','u','m'] := by
  have veto : AugmentBans.run AugmentBans.low (refusal tone) = true ↔ tone = .low := by
    rw [AugmentBans.exactLow.iff_spec, AugmentBans.Low,
      and_iff_left ((AugmentBans.bare_iff _).mp rfl)]
    simp [refusal, AugmentBans.trial, AugmentBans.Single]
  unfold effective
  rw [proposed]
  by_cases h : tone = .low
  · rw [veto.mpr h, if_pos h]
    rfl
  · rw [Bool.eq_false_iff.mpr (mt veto.mp h), if_neg h]
    rfl

def readSuffix : Mood.Affix → Option Text
  | .tumun => some (effective .low)
  | _ => none

/-- Coalesce distinct supporting governors of the same infinitive. -/
def issue (q : Request) : List (Mood.Affix × Text) :=
  ([Mood.Affix.tumun].filter (select q)).filterMap fun a =>
    (readSuffix a).map fun xs => (a,xs)

def Issued (q : Request) (a : Mood.Affix) (xs : Text) :=
  Eligible q ∧ a = .tumun ∧ xs = ['t','u','m']

-- connects: Panini.Certified.Mood | Panini.Whole.CapacityTumun | issue_iff | The common-agent construction hands the marker-free and unaugmented exponent to the internal h.
theorem issue_iff (q : Request) (a : Mood.Affix) (xs : Text) :
    (a,xs) ∈ issue q ↔ Issued q a xs := by
  simp only [issue, List.mem_filterMap, List.mem_filter, List.mem_singleton, select_iff,
    Option.map_eq_some', Prod.mk.injEq]
  have bare : readSuffix .tumun = some ['t','u','m'] := by
    simp [readSuffix,priority]
  constructor
  · rintro ⟨_,⟨rfl,e,_⟩,_,k,rfl,rfl⟩
    exact ⟨e,rfl,Option.some.inj (k.symm.trans bare)⟩
  · rintro ⟨e,rfl,rfl⟩
    exact ⟨_,⟨rfl,e,rfl⟩,_,bare,rfl,rfl⟩

def morphology : Pass Request Mood.Affix Text where
  accepts := Eligible
  allows := Issued
  run := issue
  checked := issue_iff
  progress _ := ⟨fun h => ⟨_,_,h,rfl,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

/-! Here and below the joint is inside the word. In particular, the h
cannot use a pada boundary as a fallback when an intervening i appears. -/

def joint (c : Char) (xs : Text) : Joint := ⟨['n','a'],c,xs⟩
def site (j : Joint) : FinalConsonants.Site := ⟨j,some "nah",false⟩
def entry (xs : Text) := site (joint 'h' xs)

def permit (xs : Text) (r : FinalConsonants.HRule) (c : Char) :=
  test (hActions r) ⟨entry xs,(joint c xs).sounds⟩

def place (xs : Text) : Option Joint :=
  if permit xs .nah 'D' then some (joint 'D' xs)
  else if permit xs .ordinary 'Q' then some (joint 'Q' xs)
  else none

theorem blocked (xs : Text) : permit xs .ordinary 'Q' = false := by
  rw [permit,← Bool.not_eq_true,FinalConsonants.exactH.iff_spec]
  exact fun h => h.2.2.1.2.1 rfl

theorem place_iff (xs : Text) (j : Joint) :
    place xs = some j ↔ jhalAfter (entry xs) ∧ j = joint 'D' xs := by
  have h : permit xs .nah 'D' = true ↔ jhalAfter (entry xs) := by
    rw [permit,FinalConsonants.exactNah.iff_spec]
    change ('h' = 'h' ∧ (false = true ∨ jhalAfter (entry xs)) ∧
      some "nah" = some "nah" ∧ (joint 'D' xs).sounds = (joint 'D' xs).sounds) ↔ _
    simp
  simp [place,blocked,h,eq_comm]

def cascade (xs : Text) :=
  (place xs).toList.flatMap fun j => dentalActions (site j)

def Trigger (xs tail : Text) :=
  xs = 't' :: tail ∨ xs = 'T' :: tail

theorem cascade_iff (xs : Text) (y : Joint) :
    y ∈ cascade xs ↔ ∃ tail, Trigger xs tail ∧ y = joint 'D' ('D' :: tail) := by
  simp only [cascade,List.mem_flatMap,Option.mem_toList,Option.mem_def,place_iff]
  constructor
  · rintro ⟨_,⟨_,rfl⟩,hy⟩
    have cert := (FinalConsonants.exactDental.iff_spec
      ⟨site (joint 'D' xs),y⟩).mp ((FinalConsonants.test_iff _ _).mpr hy)
    obtain ⟨_,_,c,tail,e,d,out⟩ := cert
    refine ⟨tail,?_,out⟩
    change xs = c :: tail at e
    rcases d with rfl | rfl
    · exact .inl e
    · exact .inr e
  · rintro ⟨tail,t,rfl⟩
    refine ⟨joint 'D' xs,⟨?_,rfl⟩,?_⟩
    · rcases t with rfl | rfl
      · exact ⟨'t',tail,rfl,by decide⟩
      · exact ⟨'T',tail,rfl,by decide⟩
    · apply (FinalConsonants.test_iff dentalActions
        ⟨site (joint 'D' xs),joint 'D' ('D' :: tail)⟩).mp
      apply (FinalConsonants.exactDental.iff_spec _).mpr
      refine ⟨by change 'D' ∈ "JBGQD".toList; decide,
        by change some "nah" ≠ some "DA"; decide,?_⟩
      rcases t with rfl | rfl
      · exact ⟨'t',tail,rfl,.inl rfl,rfl⟩
      · exact ⟨'T',tail,rfl,.inr rfl,rfl⟩

/-- Only the neighbouring consonant is read here. The remaining material
stays in the joint, including characters outside the short Sound inventory. -/
def voiceAt (j : Joint) : Option Text := do
  let x ← Phonemes.readSound? j.last
  let c ← j.right.head?
  let next ← Phonemes.readSound? c
  let z ← ConsonantChoice.voice x
  if ConsonantChoice.beforeVoiced {x := x, right := [next], padaEnd := false, out := z}
  then some ({j with last := Batch.B165.letter z} : Joint).sounds
  else none

def result (tail : Text) : Text := 'n' :: 'a' :: 'd' :: 'D' :: tail

theorem voiced (tail : Text) :
    voiceAt (joint 'D' ('D' :: tail)) = some (result tail) := by
  have license : ConsonantChoice.beforeVoiced
      {x := .dh, right := [.dh], padaEnd := false, out := .d} = true := by
    rw [ConsonantChoice.exactBeforeVoiced.iff_spec]
    exact ⟨⟨.dh,[],rfl,by decide⟩,(ConsonantChoice.voice_iff .dh .d).mp rfl⟩
  change (if ConsonantChoice.beforeVoiced
      {x := .dh, right := [.dh], padaEnd := false, out := .d}
      then some (result tail) else none) = _
  rw [license,if_pos rfl]

def finish (xs : Text) := (cascade xs).filterMap fun j =>
  (voiceAt j).map fun w => (j,w)

def SoundPath (xs : Text) (j : Joint) (w : Text) :=
  ∃ tail, Trigger xs tail ∧ j = joint 'D' ('D' :: tail) ∧ w = result tail

-- connects: Panini.Certified.FinalConsonants | Panini.Certified.ConsonantChoice | finish_iff | The exceptional dental and the changed suffix jointly supply the actual jaś environment, preserving every trailing segment.
theorem finish_iff (xs : Text) (j : Joint) (w : Text) :
    (j,w) ∈ finish xs ↔ SoundPath xs j w := by
  simp only [finish,List.mem_filterMap,cascade_iff,Option.map_eq_some',Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨tail,t,rfl⟩,_,h,rfl,rfl⟩
    exact ⟨tail,t,rfl,Option.some.inj (h.symm.trans (voiced tail))⟩
  · rintro ⟨tail,t,rfl,rfl⟩
    exact ⟨_,⟨tail,t,rfl⟩,_,voiced tail,rfl,rfl⟩

def phonology : Pass Text Joint Text where
  accepts xs := ∃ tail, Trigger xs tail
  allows := SoundPath
  run := finish
  checked := finish_iff
  progress xs := by
    constructor
    · rintro ⟨tail,t⟩
      exact ⟨_,_,tail,t,rfl,rfl⟩
    · rintro ⟨_,_,tail,t,_⟩
      exact ⟨tail,t⟩

theorem feeds : morphology.Feeds phonology := by
  rintro _ _ _ ⟨_,_,rfl⟩
  exact ⟨['u','m'],.inl rfl⟩

def grammar := morphology.chain phonology feeds
def run (q : Request) := (grammar.outputs q).filterMap fun w =>
  Phonemes.slpToIAST? (String.mk w)

theorem histories (q : Request) (w : Text) :
    w ∈ grammar.outputs q ↔ Eligible q ∧ w = "nadDum".toList := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨a,xs,j⟩,⟨e,_,rfl⟩,tail,t,_,rfl⟩
    have u : tail = ['u','m'] := by
      change Trigger ['t','u','m'] tail at t
      simpa [Trigger,eq_comm] using t
    exact ⟨e,by rw [u]; rfl⟩
  · rintro ⟨e,rfl⟩
    exact ⟨(.tumun,['t','u','m'],joint 'D' ['D','u','m']),⟨e,rfl,rfl⟩,
      ['u','m'],.inl rfl,rfl,rfl⟩

-- connects: Panini.Certified.Mood | Panini.Certified.FinalConsonants | sound_complete | The same actor and event must support tumun before internal h and the suffix can yield the attested infinitive.
theorem sound_complete (q : Request) (w : String) :
    w ∈ run q ↔ Eligible q ∧ w = "naddhum" := by
  have render : Phonemes.slpToIAST? (String.mk "nadDum".toList) = some "naddhum" := by
    decide
  simp only [run,List.mem_filterMap,histories]
  constructor
  · rintro ⟨_,⟨e,rfl⟩,h⟩
    exact ⟨e,Option.some.inj (h.symm.trans render)⟩
  · rintro ⟨e,rfl⟩
    exact ⟨_,⟨e,rfl⟩,render⟩

theorem progress (q : Request) : Eligible q ↔ ∃ w, w ∈ run q :=
  ⟨fun e => ⟨_,(sound_complete q _).mpr ⟨e,rfl⟩⟩,
   fun ⟨w,h⟩ => ((sound_complete q w).mp h).1⟩

/-- One finite governor scan and two nonrecursive passes. Neither the
lexical choice nor the dental contact fans out, even for repeated links. -/
theorem bound (q : Request) : (run q).length ≤ 1 := by
  have one (xs : Text) : (phonology.outputs xs).length ≤ 1 := by
    simp only [Pass.outputs,phonology,List.length_map,finish]
    apply Nat.le_trans (List.length_filterMap_le ..)
    unfold cascade
    cases place xs with
    | none => simp
    | some j =>
      simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        dentalActions,FinalConsonants.changed]
      split <;> simp
  unfold run
  apply Nat.le_trans (List.length_filterMap_le ..)
  rw [grammar,Pass.outputs_chain]
  change (((issue q).map Prod.snd).flatMap phonology.outputs).length ≤ 1
  unfold issue
  cases e : select q .tumun <;> simp [e,readSuffix,one]

def wish (actor event : Nat) : Mood.Governor :=
  {base := .wishVerb, actor := actor, content := event}

theorem witness : run ⟨7,3,[wish 3 7,wish 3 7]⟩ = ["naddhum"] := by decide

theorem controls :
    run ⟨7,3,[wish 3 8,wish 4 7]⟩ = [] ∧
    run ⟨7,3,[{wish 3 7 with base := .assessmentVerb}]⟩ = [] ∧
    place (effective .high) = none ∧
    voiceAt (joint 'D' ['t','u','m']) = none ∧
    dentalActions (site (joint 'd' ['t','u','m'])) = [] ∧
    "nahitum" ∉ run ⟨7,3,[wish 3 7]⟩ ∧ "nadtum" ∉ run ⟨7,3,[wish 3 7]⟩ := by
  decide

end Panini.Whole.EndNah
