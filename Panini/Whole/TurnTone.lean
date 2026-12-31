import Panini.Whole.GatiNames
import Panini.Whole.FinalCluster
import Panini.Certified.Coordination
import Panini.Certified.VerbScopes
import Panini.Certified.FutureActions
import Panini.Certified.AccentBases
import Panini.Certified.FurtherPitch
import Panini.Certified.FinalAccent
import Panini.Certified.NasalPositions
import Panini.Certified.LexicalChanges
import Panini.Certified.Sandhi

/-!
# Two simultaneous peaks and the accent left by a lost vowel

A single immediate prādi in its ordinary verbal use, followed by the
linked nonfinite member. Compare Vedic transitive pari + stṛñ in the
sense of covering with agentive directional añc after parā, prati, ni
or adhi. We look for the kṛtya reading of tavai with a specified object
or the strong masculine nominative singular of the directional noun.
The alternatives concern pitch in those constructions. This is not
an enumeration of all possible kṛts. Word and action identifiers, links,
finite status, the actor and objects and the intended denotation are
input. We assume the lexical pairing, the initial high of each prefix,
ordinary verbal senses without competing particle readings, the prepared
base stari- (including iṭ), and, for directional añc, -ac after loss of
n and of the singleton v. The suffix history survives that loss. The
noun's strong su with consonantal residue s is supplied.

Kāśikā and Nyāsa, with numbers following the project and the Kāśikā
subheadings where the page headers differ.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.18.htm
  The compatible gati enters an obligatory tatpuruṣa.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.14.htm
  paristaritavai beside paristaritavyam, with stṛñ identified by Nyāsa.
  This is the gerundival reading. We do not use an infinitival grant.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.59.htm
  añc with an upapada, illustrated by prāṅ and pratyaṅ among others.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.200.htm
  Both ends of the independently accented tavai derivative are high.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.139.htm
  The general kṛt treatment keeps the second member's lexical contour.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.51.htm
  paristaritavai. The adjacent gati and the end are high together.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.52.htm
  parāṅ retains initial high. The ik test still excludes prati after
  gliding. Nyāsa also details num, loss of su and c, and final velarization.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.53.htm
  nyaṅ and adhyaṅ. Nyāsa explains why the former alone takes svarita.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.4.htm
  Glide before unlike a, contraction for ā + a, pitch of a after yaṇ.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.70.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.62.htm
  Strong num after the earlier loss, singleton su deletion and ku.

The cited words are segmental examples. The lists below predict primary
pitch in vowel order. No dependent recitation tones, weak cases, worship
reading, further compounds, external sandhi, other affixes of 6.2.50 or
the distinct īṣad construction of 6.2.54. GatiTone covers past kṛta,
VedaWitness omits tavai and DirectionWord starts with a prepared stem.
-/

namespace Panini.Whole.TurnTone
open Batch Certified
open B126 (Phone Form)
open CompoundPitch (Pitch)

inductive Lexeme where
  | spread | away | opposite | down | over
  deriving DecidableEq

def Lexeme.first : Lexeme → String
  | .spread => "pari"
  | .away => "parā"
  | .opposite => "prati"
  | .down => "ni"
  | .over => "adhi"

def Lexeme.root (l : Lexeme) := if l = .spread then "stṛ" else "añc"

structure Input where
  lex : Lexeme
  first : Nat
  event : Nat
  links : List Nat
  finite : List Nat := []
  register : FutureActions.Register := .common
  actor : Nat
  objects : List Nat := []
  sense : FutureActions.Denotation

def site (x : Input) : Gati.Site :=
  ⟨{item := .lexeme x.lex.first, related := x.links},
    ⟨x.event,.other x.lex.root,x.lex != .spread⟩,true,[x.lex.root]⟩

def label (x : Input) := Gati.decode (site x) true
def verbal (x : Input) := (Gati.labels (label x)).contains .gati

def Link (x : Input) :=
  x.first ≠ x.event ∧ x.first ∉ x.finite ∧ x.event ∉ x.finite ∧ x.event ∈ x.links

def plan (x : Input) := Coordination.Plan.join .tatpurusa [x.first,x.event]

def pair (x : Input) : Coordination.Particle :=
  { context :=
      ⟨⟨⟨x.first,x.lex.first,none⟩,⟨x.event,x.lex.root,none⟩,
        x.links.map (x.first,·)⟩,x.finite⟩
    indeclinables := []
    gati := if verbal x then [x.first] else []
    pradi := if Stack.registered (site x).action (Gati.token (site x)) then [x.lex.first] else []
    karmapravacaniya :=
      if (Gati.labels (label x)).contains .karmapravacaniya then [x.first] else [] }

def joined (x : Input) :=
  Gati.checked (site x) x.first true && label x == .preverb &&
    Coordination.particleRun ⟨pair x,plan x⟩

theorem linked (x : Input) :
    Gati.Legal (site x) .preverb ↔ x.event ∈ x.links := by
  have mem : x.lex.first ∈ B015.pradi := by cases h : x.lex <;> decide
  simp [Gati.Legal,Gati.Prior,Gati.Named,Gati.Linked,Stack.KP,Stack.Basis,
    Stack.Member,Stack.context,B017.candidates,site,Gati.token,Gati.key,mem]

theorem named {x : Input} (h : Link x) : label x = .preverb :=
  (Gati.recovers _ _ ((linked x).mpr h.2.2.2)).2

theorem designated {x : Input} (h : Link x) : verbal x = true := by
  rw [verbal,named h]
  rfl

-- connects: Panini.Whole.GatiNames | Panini.Certified.Coordination | joined_iff | Only the checked preverb attached to this event can supply the two nonfinite occurrences to the tatpuruṣa plan.
theorem joined_iff (x : Input) : joined x = true ↔ Link x := by
  simp only [joined,Bool.and_eq_true,Gati.checked_iff,beq_iff_eq,
    Coordination.exactParticles.iff_spec]
  constructor
  · rintro ⟨⟨a,b⟩,c,_,_⟩
    have l : Gati.Legal (site x) (label x) := (Gati.resolves _ _ a).1
    rw [b,linked] at l
    exact ⟨c.1,c.2.2.1,c.2.2.2,l⟩
  · intro h
    have r := Gati.recovers _ _ ((linked x).mpr h.2.2.2)
    refine ⟨r,⟨h.1,.inl ?_,h.2.1,h.2.2.1⟩,.inr (.inl ?_),rfl⟩
    · exact List.mem_map.mpr ⟨x.event,h.2.2.2,rfl⟩
    · simp [pair,designated h]

inductive Affix where
  | tavai | kvin
  deriving DecidableEq

def selected (l : Lexeme) := if l = .spread then Affix.tavai else .kvin

def Intent (x : Input) :=
  if x.lex = .spread then
    x.register = .vedic ∧ ∃ i ∈ x.objects, x.sense = .object i
  else x.sense = .agent x.actor

def Domain (x : Input) := Link x ∧ Intent x

def covering (x : Input) : FutureActions.Query FutureActions.Gerundive :=
  let v : FutureActions.Host := ⟨x.lex.root,x.event⟩
  ⟨v,⟨x.register,x.objects,x.sense⟩,⟨v,.grant "tavai"⟩⟩

def turning (x : Input) : VerbScopes.Kvin :=
  let p := if label x = .preverb then VerbScopes.Prior.preverb x.lex.first else .alone
  let role := if x.sense = .agent x.actor then Absolutives.Denoted.agent else .other
  ⟨.anc,p,role,"kvin",.attach p .anc false⟩

def licensed (x : Input) :=
  if x.lex = .spread then
    !x.objects.isEmpty && FutureActions.check FutureActions.vedicKrtya (covering x)
  else VerbScopes.kvin (turning x)

theorem licensed_iff {x : Input} (h : Link x) : licensed x = true ↔ Intent x := by
  unfold licensed Intent
  split
  · cases e : x.objects <;>
      simp [FutureActions.exactVedicKrtya.iff_spec,FutureActions.VedicKrtya,
        FutureActions.fixed,covering,e]
  · by_cases a : x.sense = .agent x.actor <;>
      simp [VerbScopes.exactKvin.iff_spec,VerbScopes.KvinSpec,turning,named h,a]

def form (x : Input) : Option Affix :=
  if joined x && licensed x then
    some (if x.lex.root = "añc" then Affix.kvin else .tavai)
  else none

-- connects: Panini.Certified.VerbScopes | Panini.Certified.FutureActions | admission | Only a linked agentive añc or the Vedic object of the covering action can supply the corresponding marked derivative.
theorem admission (x : Input) (k : Affix) :
    form x = some k ↔ Domain x ∧ k = selected x.lex := by
  by_cases h : Link x
  · have a : (if x.lex.root = "añc" then Affix.kvin else .tavai) = selected x.lex := by
      cases e : x.lex <;> rfl
    simp [form,joined_iff,h,licensed_iff h,Domain,a,eq_comm (a := k)]
  · simp [form,joined_iff,h,Domain]

/-! The primary contour is resolved on the original slots. The same
prefix, suffix history and lexical contour go to both accent families. -/

def bare : AccentBases.Ask :=
  ⟨{base := "stari",ending := "tavE",suffix := .tavai,register := .otherVedic},
    [.udatta,.low,.low,.udatta]⟩

theorem bare_high : AccentBases.bothEdges bare = true := by
  rw [AccentBases.exactBoth.iff_spec]
  exact ⟨rfl,rfl,by decide,[.low,.low],rfl,rfl,by simp⟩

def firstMember (l : Lexeme) : CompoundPitch.Member :=
  ⟨l.first,⟨.high,.low⟩,if l = .down then [] else [⟨.low,.low⟩]⟩

def accent : B132.Tone → Pitch
  | .udatta => .high
  | .svarita => .svarita
  | .low => .low

def secondMember : Affix → CompoundPitch.Member
  | .tavai =>
    ⟨"staritavai",⟨.high,.low⟩,bare.out.tail.map (fun t => ⟨accent t,.low⟩)⟩
  | .kvin => ⟨"añc",⟨.high,.low⟩,[]⟩

def Affix.tag : Affix → FurtherPitch.Krt
  | .tavai => ⟨"tavai","tavai",[]⟩
  | .kvin => ⟨"kvin","v",['k','i','n']⟩

/-- The sole linked action is locally numbered zero on the pitch tier.
Its designation is computed on the original identifiers before projection. -/
def trial (l : Lexeme) (k : Affix) (g : Bool) : FurtherPitch.Derivation :=
  { focus := firstMember l
    ending := if l = .away then .a else .i
    gatiOf := if g then some 0 else none
    root := l.root, affix := some k.tag
    derivative := secondMember k, tones := [] }

def toFinal : Pitch → FinalAccent.Pitch
  | .high => .high | .low => .low | .svarita => .svarita

def fromFinal : FinalAccent.Pitch → Pitch
  | .high => .high | .low => .low | .svarita => .svarita

def slot (b : CompoundPitch.Beat) : FinalAccent.Slot := {lexical := toFinal b.lexical}

def convert (m : CompoundPitch.Member) : FinalAccent.Member :=
  ⟨m.key,slot m.head,m.tail.map slot⟩

def frame (d : FurtherPitch.Derivation) : FinalAccent.Frame :=
  { left := convert d.focus, right := convert d.derivative, kind := .tatpurusa
    gati := d.gatiOf == some d.verbId
    rightAffix := d.affix.map (fun a => .other a.key) }

def natural (d : FurtherPitch.Derivation) :=
  let b := frame d
  let ps := FinalAccent.score b .natural
  if FinalAccent.run .natural FinalAccent.derivative ⟨b,ps⟩ then
    some (ps.map fromFinal)
  else none

def exceptionAt (d : FurtherPitch.Derivation) (test : FurtherPitch.Derivation → Bool)
    (dual : Bool) :=
  FurtherPitch.applyGati test dual {d with tones := FurtherPitch.voices d dual}

def winner (d : FurtherPitch.Derivation) :=
  if exceptionAt d FurtherPitch.twoPeaks true then some (FurtherPitch.voices d true)
  else if exceptionAt d FurtherPitch.turnAlso false ||
          exceptionAt d FurtherPitch.turnOther false then some (FurtherPitch.voices d false)
  else natural d

def primary (l : Lexeme) (k : Affix) (g : Bool) :=
  if k = .tavai ∧ AccentBases.bothEdges bare ≠ true then none else winner (trial l k g)

theorem general (l : Lexeme) (k : Affix) :
    natural (trial l k true) =
      some ((FinalAccent.score (frame (trial l k true)) .natural).map fromFinal) := by
  let b := frame (trial l k true)
  have fire : FinalAccent.run .natural FinalAccent.derivative
      ⟨b,FinalAccent.score b .natural⟩ = true := by
    rw [FinalAccent.exactDerivative.iff_spec]
    exact ⟨⟨⟨rfl,.inl rfl⟩,.other k.tag.key,rfl⟩,(FinalAccent.pattern_iff ..).mpr rfl⟩
  exact if_pos fire

theorem dual_iff (l : Lexeme) (k : Affix) :
    exceptionAt (trial l k true) FurtherPitch.twoPeaks true = true ↔ k = .tavai := by
  rw [exceptionAt,FurtherPitch.exactTwoPeaks.iff_spec,FurtherPitch.TwoPeaks,
    FurtherPitch.voice_iff]
  cases k <;> simp [FurtherPitch.Accompanying,FurtherPitch.Entered,trial,Affix.tag] <;> rfl

theorem turn_iff (l : Lexeme) (k : Affix) :
    exceptionAt (trial l k true) FurtherPitch.turnOther false = true ↔
      k = .kvin ∧ l = .away := by
  rw [exceptionAt,FurtherPitch.exactTurnOther.iff_spec,FurtherPitch.TurnOther,
    FurtherPitch.voice_iff]
  cases k <;> cases l <;> simp [FurtherPitch.Turn,trial,Affix.tag,Lexeme.root] <;> rfl

theorem additional_iff (l : Lexeme) (k : Affix) :
    exceptionAt (trial l k true) FurtherPitch.turnAlso false = true ↔
      k = .kvin ∧ (l = .down ∨ l = .over) := by
  rw [exceptionAt,FurtherPitch.exactTurnAlso.iff_spec,FurtherPitch.TurnAlso,
    FurtherPitch.voice_iff]
  cases k <;> cases l <;>
    simp [FurtherPitch.Turn,trial,Affix.tag,Lexeme.root,firstMember,Lexeme.first] <;> rfl

def beforeContact : Lexeme → List Pitch
  | .spread => [.high,.low,.low,.low,.low,.high]
  | .down => [.high,.low]
  | .opposite => [.low,.low,.high]
  | _ => [.high,.low,.low]

-- connects: Panini.Certified.FurtherPitch | Panini.Certified.FinalAccent | priority | Simultaneous peaks, retention before directional añc, and the ni and adhi extension take precedence over retaining the kṛt alone. Prati leaves the ordinary grant intact.
theorem priority (l : Lexeme) :
    primary l (selected l) true = some (beforeContact l) := by
  rw [primary,if_neg (fun p => p.2 bare_high),winner]
  have dual := dual_iff l (selected l)
  have retained : (exceptionAt (trial l (selected l) true) FurtherPitch.turnAlso false ||
      exceptionAt (trial l (selected l) true) FurtherPitch.turnOther false) = true ↔
      (selected l = .kvin ∧ (l = .down ∨ l = .over)) ∨
      (selected l = .kvin ∧ l = .away) := by
    rw [Bool.or_eq_true,additional_iff,turn_iff]
  cases l
  · rw [if_pos (dual.mpr rfl)]
    rfl
  all_goals rw [if_neg (mt dual.mp (by decide))]
  · rw [if_pos (retained.mpr (by decide))]
    rfl
  · rw [if_neg (mt retained.mp (by decide)),general]
    rfl
  all_goals rw [if_pos (retained.mpr (by decide))]; rfl

/-! For the nominal branch take the last vowel after junction. Before
a strong su, num restores n between that vowel and c. Thus loss of su
exposes nc, whose surviving n still belongs to a kvin formation. -/

def cluster (p : Form) (v : Phone) : FinalCluster.Cluster := ⟨p,v,.n,.c⟩

def restore (p : Form) (v : Phone) :=
  let src := (p ++ [v,.p .c]).map Grammar.Phonemes.from126
  let dst := (cluster p v).whole.map Grammar.Phonemes.from126
  CompoundGender.check NasalPositions.markerN ⟨⟨src,.anc true,[],true,.strong⟩,dst⟩

def dropSu (p : Form) (v : Phone) :=
  LexicalChanges.loss68
    ⟨p ++ [v,.p .n],.p .c,.neither,.su,false,.p .s,[],(cluster p v).whole⟩

theorem restored (p : Form) {v : Phone} (h : WordEndings.Vowel v) :
    restore p v = true := by
  have av : Augments.Ac (Grammar.Phonemes.from126 v) := by
    rw [← NasalPositions.ac_ok]
    have m := (WordEndings.vowel_iff v).mpr h
    cases v <;> exact m
  rw [restore,NasalPositions.exactMarker.iff_spec]
  refine ⟨rfl,.inl rfl,p.map Grammar.Phonemes.from126,Grammar.Phonemes.from126 v,
    [.listed .c],?_,av,?_,?_⟩
  · simp [Grammar.Phonemes.from126]
  · simp only [List.mem_singleton]
    rintro z rfl
    rw [← NasalPositions.ac_ok]
    decide
  · simp [cluster,FinalCluster.Cluster.whole,FinalCluster.Cluster.before,Grammar.Phonemes.from126]

theorem exposed (p : Form) (v : Phone) : dropSu p v = true := by
  rw [dropSu,LexicalChanges.exactEnding.iff_spec]
  refine ⟨.inl ⟨rfl,.inl rfl⟩,rfl,rfl,?_⟩
  simp [cluster,FinalCluster.Cluster.whole,FinalCluster.Cluster.before]

def edge (k : Affix) (p : Form) (v : Phone) : Option Form := do
  if !(restore p v && dropSu p v) then none else
  let e ← FinalCluster.reduce (cluster p v) (some "añc")
  if ConsonantChoice.kvin
      {x := e.tip,root := some "añc",affixes := [k.tag.key],out := .«ṅ»} then
    some (e.body ++ [.p .«ṅ»])
  else none

-- connects: Panini.Whole.FinalCluster | Panini.Certified.ConsonantChoice | edge_eq | After the cluster loses c the remaining n can undergo ku by the surviving root's kvin history even though the original last consonant is gone.
theorem edge_eq (k : Affix) (p : Form) {v : Phone} (h : WordEndings.Vowel v) :
    edge k p v = if k = .kvin then some (p ++ [v,.p .«ṅ»]) else none := by
  have valid : FinalCluster.Valid (cluster p v) :=
    ⟨h,(ConsonantChoice.hal_iff .n).mp (by decide),
      (ConsonantChoice.hal_iff .c).mp (by decide)⟩
  have cut : FinalCluster.reduce (cluster p v) (some "añc") =
      some ⟨p ++ [v],.n,none⟩ := by
    rw [FinalCluster.reduction_iff _ _ valid]
    exact .inr (.inr ⟨by simp [cluster],by simp [cluster],by simp [cluster],rfl⟩)
  have ku : ConsonantChoice.kvin
      {x := .n,root := some "añc",affixes := [k.tag.key],out := .«ṅ»} = true ↔
      k = .kvin := by
    rw [ConsonantChoice.exactKvin.iff_spec]
    cases k <;> simp [ConsonantChoice.KvinSpec,ConsonantChoice.Ku,Affix.tag]
  simp [edge,restored p h,exposed,cut,ku]

/-! Preserve the actual pitch of the vowel which is about to become
y. The input in this step is the *winning* contour, never the bare
prefix contour. -/

def tone : Pitch → WordEndings.Tone
  | .high => .high | .low => .low | .svarita => .svarita

def glideTone (left right : Pitch) :=
  if WordEndings.glideAccent
      ⟨.y,some (tone left),⟨.a,tone right,false⟩,⟨.a,.svarita,false⟩⟩ then
    Pitch.svarita
  else right

theorem glide_eq (left right : Pitch) :
    glideTone left right =
      if left ≠ .low ∧ right = .low then .svarita else right := by
  have sound : WordEndings.glideAccent
      ⟨.y,some (tone left),⟨.a,tone right,false⟩,⟨.a,.svarita,false⟩⟩ = true ↔
      left ≠ .low ∧ right = .low := by
    rw [WordEndings.exactGlideAccent.iff_spec]
    cases left <;> cases right <;> simp [WordEndings.GlideAccentSpec,tone]
  unfold glideTone
  by_cases h : left ≠ .low ∧ right = .low
  · rw [if_pos (sound.mpr h),if_pos h]
  · rw [if_neg (mt sound.mp h),if_neg h]

def stemStart : Lexeme → Form
  | .away => [.p .p,.p .a,.p .r]
  | .opposite => [.p .p,.p .r,.p .a,.p .t]
  | .down => [.p .n]
  | .over => [.p .a,.p .dh]
  | .spread => [.p .p,.p .a,.p .r]

def meeting (l : Lexeme) (out : List Sandhi.Letter) : Sandhi.Window :=
  ⟨if l = .away then Sandhi.aa else Sandhi.basic .i,Sandhi.basic .a,true,out⟩

def merge (l : Lexeme) := Sandhi.homogeneous (meeting l [Sandhi.aa])

def glide (l : Lexeme) :=
  Sandhi.beforeVowel Sandhi.yan (meeting l [Sandhi.basic .y,Sandhi.basic .a])

theorem merge_iff (l : Lexeme) : merge l = true ↔ l = .away := by
  rw [merge,Sandhi.exactHomogeneous.iff_spec]
  by_cases h : l = .away <;>
    simp [Sandhi.Homogeneous,meeting,h,Sandhi.Family,Sandhi.basic,Sandhi.aa,Sandhi.ii,
      Sandhi.Letter.base,Phone.radical]

theorem glide_iff (l : Lexeme) : glide l = true ↔ l ≠ .away := by
  rw [glide,Sandhi.exactGlide.iff_spec]
  have a : Sandhi.Ac (Sandhi.basic .a) := .inl (by simp [Sandhi.Short])
  by_cases h : l = .away <;>
    simp [Sandhi.BeforeVowel,Sandhi.MapsTo,meeting,a,h,Sandhi.yanRows,
      Sandhi.basic,Sandhi.aa,Sandhi.Letter.base,Phone.radical,Sandhi.Ac,Sandhi.Short]

structure Answer where
  spelling : String
  tones : List Pitch
  deriving DecidableEq

def contact (l : Lexeme) (k : Affix) (front : List Pitch) (left right : Pitch) :=
  if merge l then
    if left = .low ∧ right = .low then
      (edge k (stemStart l) .aa).map fun w =>
        Answer.mk (FinalCluster.spell w) (front ++ [.low])
    else none
  else if glide l then
    (edge k (stemStart l ++ [.p .y]) (.p .a)).map fun w =>
      Answer.mk (FinalCluster.spell w) (front ++ [glideTone left right])
  else none

def finish (l : Lexeme) (k : Affix) (ps : List Pitch) : Option Answer :=
  match k with
  | .tavai => some ⟨l.first ++ (secondMember k).key,ps⟩
  | .kvin =>
    match ps.reverse with
    | right :: left :: rest => contact l k rest.reverse left right
    | _ => none

def result : Lexeme → Answer
  | .spread => ⟨"paristaritavai",[.high,.low,.low,.low,.low,.high]⟩
  | .away => ⟨"parāṅ",[.high,.low]⟩
  | .opposite => ⟨"pratyaṅ",[.low,.high]⟩
  | .down => ⟨"nyaṅ",[.svarita]⟩
  | .over => ⟨"adhyaṅ",[.high,.low]⟩

-- connects: Panini.Certified.Sandhi | Panini.Certified.WordEndings | realized | Only ni loses a high i before low a. Adhi loses a low i and the surviving high of prati belongs to añc itself.
theorem realized (l : Lexeme) :
    finish l (selected l) (beforeContact l) = some (result l) := by
  have va : WordEndings.Vowel (.p .a) := (WordEndings.vowel_iff _).mp (by decide)
  have vl : WordEndings.Vowel .aa := (WordEndings.vowel_iff _).mp (by decide)
  cases l
  · rfl
  all_goals
    simp only [selected,reduceCtorEq,if_false,beforeContact,finish,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.cons_append,contact,merge_iff,glide_iff,
      edge_eq _ _ vl,edge_eq _ _ va,glide_eq]
    rfl

/-! All searches are bounded by the supplied finite lists and fixed
inventories. Form, primary pitch and realization each return at most
one result. In particular the two peaks cannot be alternative paths. -/

abbrev Trace := Affix × List Pitch

def run (x : Input) : List (Trace × Answer) :=
  (do
    let k ← form x
    let ps ← primary x.lex k (verbal x)
    let y ← finish x.lex k ps
    pure ((k,ps),y) : Option (Trace × Answer)).toList

def Evidence (x : Input) (t : Trace) (y : Answer) :=
  Domain x ∧ t = (selected x.lex,beforeContact x.lex) ∧ y = result x.lex

theorem singleton {x : Input} (h : Domain x) :
    run x = [((selected x.lex,beforeContact x.lex),result x.lex)] := by
  have a := (admission x (selected x.lex)).mpr ⟨h,rfl⟩
  simp [run,a,designated h.1,priority,realized]

theorem reject {x : Input} (h : ¬ Domain x) : run x = [] := by
  have f : form x = none := by
    cases e : form x with
    | none => rfl
    | some k => exact False.elim (h ((admission x k).mp e).1)
  simp [run,f]

-- connects: Panini.Certified.FurtherPitch | Panini.Whole.FinalCluster | complete | The surviving compound spelling and contour are paired with the same licensed kṛt and its pre-junction pitches.
theorem complete (x : Input) (t : Trace) (y : Answer) :
    (t,y) ∈ run x ↔ Evidence x t y := by
  by_cases h : Domain x
  · simp [singleton h,Evidence,h]
  · simp [reject h,Evidence,h]

theorem progress {x : Input} (h : Domain x) :
    ((selected x.lex,beforeContact x.lex),result x.lex) ∈ run x := by
  exact (complete ..).mpr ⟨h,rfl,rfl⟩

def grammar : Pass Input Trace Answer where
  accepts := Domain
  allows := Evidence
  run := run
  checked := complete
  progress _ := ⟨fun h => ⟨_,_,(complete ..).mp (progress h)⟩,fun ⟨_,_,h⟩ => h.1⟩

theorem bound (x : Input) : (run x).length ≤ 1 := by
  by_cases h : Domain x
  · simp [singleton h]
  · simp [reject h]

theorem contrasts {x : Input} {t : Trace} {y : Answer} (h : (t,y) ∈ run x) :
    (y.tones.count .high = 2 ↔ x.lex = .spread) ∧
    (.svarita ∈ y.tones ↔ x.lex = .down) ∧
    (t.2.head? = some .low ↔ x.lex = .opposite) := by
  obtain ⟨_,rfl,rfl⟩ := (complete ..).mp h
  cases e : x.lex <;> decide

def cover : Input :=
  {lex := .spread, first := 5, event := 8, links := [8], register := .vedic,
   actor := 3, objects := [4,9], sense := .object 9}

def down : Input :=
  {lex := .down, first := 5, event := 8, links := [7,8], actor := 3, sense := .agent 3}

theorem examples :
    grammar.outputs cover = [⟨"paristaritavai",[.high,.low,.low,.low,.low,.high]⟩] ∧
    grammar.outputs down = [⟨"nyaṅ",[.svarita]⟩] ∧
    grammar.outputs {down with lex := .over} = [⟨"adhyaṅ",[.high,.low]⟩] ∧
    grammar.outputs {down with lex := .opposite} = [⟨"pratyaṅ",[.low,.high]⟩] ∧
    grammar.outputs {down with lex := .away} = [⟨"parāṅ",[.high,.low]⟩] := by
  decide +kernel

theorem controls :
    run {cover with register := .common} = [] ∧
    run {cover with sense := .object 11} = [] ∧
    run {down with sense := .agent 9} = [] ∧
    run {down with first := 8} = [] ∧
    run {down with links := [7]} = [] ∧
    run {down with finite := [8]} = [] ∧
    (⟨"paristaritavai",[.low,.low,.high,.low,.low,.high]⟩ : Answer) ∉ grammar.outputs cover ∧
    (⟨"paristaritavai",[.high,.low,.low,.low,.low,.low]⟩ : Answer) ∉ grammar.outputs cover ∧
    (⟨"nyaṅ",[.high]⟩ : Answer) ∉ grammar.outputs down ∧
    (⟨"adhyaṅ",[.high,.svarita]⟩ : Answer) ∉ grammar.outputs {down with lex := .over} := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end Panini.Whole.TurnTone
