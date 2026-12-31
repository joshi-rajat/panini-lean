import Panini.Whole.KeeperTone
import Panini.Whole.GoingKrt
import Panini.Derivation.PastNominals
import Panini.Certified.Tense
import Panini.Certified.RootFormation
import Panini.Certified.RootChanges
import Panini.Certified.FinalAccent

/-!
# From the locus or source of a birth to the high vowel of a -ja compound

An ordinary, unprefixed agent expression with past jan, one nominal
dependent, and a simple ḍa derivative. Take the analysed role, denotation
(including whether a source names a genus), discourse intervals, links
and records of prior expression as data. Only the shown lexical readings
with unchanged first stem at j contact and regular internal sup loss are
considered. No claim about which real objects can be places of birth.
The comments below identify the examples separately from the predictions.

The locative in the formulation of the prescription is distinct from
the case assigned to the actual nominal. Kāśikā on 3.1.92 itself uses
upasaraja. Kāśikā on 3.2.97 and Nyāsa on 6.2.82 give the locative
analyses of upasaraja and kuṭīja. At 3.2.98 buddhi is the nonclass source
and aśva the excluded class reading. We omit the extensions of 3.2.101.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.36.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.28.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.92.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.97.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.98.htm

The internal case is technical, before phonological realization.
We consider only the luk readings exhibited by the source stems.
No aluk, time expressions, mandurā shortening or competing kṛt endings.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.143.htm

Nyāsa at 82 and 83 treats both as exceptions to the kṛt accent.
Kāśikā at 83 includes long-final āmalakīja and gives dagdhajāni
tṛṇāni as the short, two-vowel contrast. We use the readings with
āmalakī and dagdha as locations for these accent tests. Their case
paraphrases are model inputs. The two passages list the compounds.
The acute marks the computed primary pitch of the *stem*. We leave
inflection and dependent recitation tones open.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.139.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.82.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.83.htm

PastNominals stops at unaccented ja, GoingKrt analyzes ḍa after gam
and KeeperTone transcribes aṇ compounds. Reuse their cut, suffix
analysis and writing machinery with a new three-way pitch decision.
-/

namespace Panini.Whole.RiderTone

open Batch Certified Derivation
open KeeperTone (count Printed)
open B132 (Pattern acute)

inductive Noun where
  | kuti | sami | kasa | tusa | bhrastra | vata | upasara | amalaki
  | dagdha | buddhi | samskara | asva
  deriving DecidableEq

def Noun.key : Noun → String
  | .kuti => "kuṭī" | .sami => "śamī" | .kasa => "kāśa" | .tusa => "tuṣa"
  | .bhrastra => "bhrāṣṭra" | .vata => "vaṭa" | .upasara => "upasara"
  | .amalaki => "āmalakī" | .dagdha => "dagdha" | .buddhi => "buddhi"
  | .samskara => "saṃskāra" | .asva => "aśva"

structure Input where
  noun : Noun
  arg : CaseAssignment.Argument
  genus : Bool
  number : B063.Count := .sg
  time : Tense.Calendar
  root : Tense.Root := .jan
  links : List (Nat × Nat)
  finite : List Nat := []

def Input.left (x : Input) := x.arg.target.nominal
def Input.head (x : Input) := x.arg.target.predicate

def place (x : Input) :=
  CaseAssignment.locative ⟨⟨.other,.argument x.arg⟩,x.number,.loc,B063.sup .loc x.number⟩

def origin (x : Input) :=
  CaseAssignment.assign [.source] .abl ⟨x.arg,x.number,.abl,B063.sup .abl x.number⟩

def ending (x : Input) : Tense.Ending :=
  if place x then .seventh else if origin x then .fifth else .other

theorem case_iff (x : Input) :
    (ending x = .seventh ↔ CaseAssignment.Unexpressed x.arg ∧ x.arg.target.role = .locus) ∧
    (ending x = .fifth ↔ CaseAssignment.Unexpressed x.arg ∧ x.arg.target.role = .source) := by
  have l : place x = true ↔ CaseAssignment.Unexpressed x.arg ∧ x.arg.target.role = .locus := by
    rw [place,CaseAssignment.exactLocative.iff_spec]
    simp [CaseAssignment.locativeSpec,CaseAssignment.Locus,CaseAssignment.Distance,
      CaseAssignment.Reads,B063.readSupIff]
  have s : origin x = true ↔ CaseAssignment.Unexpressed x.arg ∧ x.arg.target.role = .source := by
    rw [origin,CaseAssignment.exactSource.iff_spec]
    simp [CaseAssignment.sourceSpec,CaseAssignment.Reads,B063.readSupIff]
  by_cases h : place x = true
  · have a := l.mp h
    simp [ending,h,a.1,a.2]
  · simp [ending,h,mt l.mpr h,s]
    split <;> decide

def proposal (x : Input) : Tense.Compound :=
  {time := x.time,root := x.root,result := .give .da,
   terms := [⟨.other x.left,ending x,false,x.genus⟩]}

def grant (x : Input) := Tense.locative (proposal x) || Tense.source (proposal x)

def Eligible (x : Input) :=
  CaseAssignment.Unexpressed x.arg ∧
  (x.arg.target.role = .locus ∨ (x.arg.target.role = .source ∧ x.genus = false)) ∧
  x.root = .jan ∧ Tense.Past x.time

-- connects: Panini.Certified.CaseAssignment | Panini.Certified.Tense | grant_iff | The generated seventh and fifth cases license the same past derivative with a genus restriction only on the source.
theorem grant_iff (x : Input) : grant x = true ↔ Eligible x := by
  simp only [grant,Bool.or_eq_true,Tense.exactPlace.iff_spec,Tense.exactSource.iff_spec,
    Tense.PlaceLaw,Tense.SourceLaw,Tense.JanLaw,proposal,List.mem_singleton,
    exists_eq_left,and_true,(case_iff x).1,(case_iff x).2,Eligible]
  constructor
  · rintro (⟨⟨u,l⟩,j,t⟩ | ⟨⟨g,u,s⟩,j,t⟩)
    · exact ⟨u,.inl l,j,t⟩
    · exact ⟨u,.inr ⟨s,g⟩,j,t⟩
  · rintro ⟨u,l|⟨s,g⟩,j,t⟩
    · exact .inl ⟨⟨u,l⟩,j,t⟩
    · exact .inr ⟨⟨g,u,s⟩,j,t⟩

def mention (x : Input) : ClassMarkers.Environment :=
  let loc := ending x == .seventh
  let w : ClassMarkers.Word := ⟨x.left,x.noun.key,if loc then .seventh else .fifth⟩
  ⟨if loc then ⟨3,2,97⟩ else ⟨3,2,98⟩,x.head,[⟨.seventh,if grant x then [w] else []⟩],
   x.links,("upapada",w)⟩

-- connects: Panini.Certified.Tense | Panini.Certified.ClassMarkers | designation | Both metalinguistic locatives require the licensed nominal to govern this exact jan occurrence.
theorem designation (x : Input) :
    ClassMarkers.designate (mention x) = true ↔ Eligible x ∧ (x.left,x.head) ∈ x.links := by
  have l : Obligation.AfterHeading ⟨3,2,97⟩ := (Obligation.inScope_iff _).mp rfl
  have s : Obligation.AfterHeading ⟨3,2,98⟩ := (Obligation.inScope_iff _).mp rfl
  rw [ClassMarkers.exactUpapada.iff_spec]
  by_cases g : Eligible x <;> cases h : ending x <;>
    simp [ClassMarkers.Designate,mention,h,grant_iff,g,l,s]

/-- Feed the ḍ marker and audible residue to the actual jan cut.
Only suffix data from the gam analysis are shared. -/
def cut : StemElisions.Bha :=
  {prior := [],body := PastNominals.jan,part := .other,bha := false,
   following := (GoingKrt.rootSite .da).following,
   out := B158.ditEdit true PastNominals.jan}

def right : String :=
  String.mk (if StemElisions.tiDrop cut then cut.out else cut.body) ++
    String.mk cut.following.sounds

-- connects: Panini.Whole.GoingKrt | Panini.Certified.StemElisions | right_eq | The shared ḍa analysis licenses removal of an, even at a non-bha root.
-- connects: Panini.Derivation.PastNominals | Panini.Certified.StemElisions | right_eq | Check the proposed split of jan before using its residue as the pitch-bearing member.
theorem right_eq : right = "ja" := by
  have marker := GoingKrt.common_residue .da
  have ok : StemElisions.tiDrop cut = true := by
    rw [StemElisions.exactTiDrop.iff_spec]
    refine ⟨?_, 'a',['n'],PastNominals.jan_split.2.1.symm,by decide,by simp; decide⟩
    simp [cut,GoingKrt.rootSite,marker.2.2]
  unfold right
  rw [if_pos ok]
  change String.mk (B158.ditEdit true PastNominals.jan) ++ GoingKrt.audible .da = _
  rw [marker.2.1]
  exact PastNominals.jan_split.2.2.1

def governor (x : Input) : Coordination.Governor :=
  ⟨⟨⟨⟨x.left,x.noun.key,none⟩,⟨x.head,right,none⟩,x.links⟩,x.finite⟩,
    if ClassMarkers.designate (mention x) then [(x.left,x.head)] else []⟩

def plan (x : Input) := Coordination.Plan.join .tatpurusa [x.left,x.head]
def formed (x : Input) := Coordination.regular ⟨governor x,plan x⟩

def Domain (x : Input) :=
  Eligible x ∧ (x.left,x.head) ∈ x.links ∧ x.left ≠ x.head ∧
    x.left ∉ x.finite ∧ x.head ∉ x.finite

-- connects: Panini.Certified.ClassMarkers | Panini.Certified.Coordination | formation | A genuine governed word is required in addition to the nonfinite semantic dependency.
theorem formation (x : Input) : formed x = true ↔ Domain x := by
  have u : (x.left,x.head) ∈ (governor x).upapadaOf ↔
      Eligible x ∧ (x.left,x.head) ∈ x.links := by simp [governor,designation]
  rw [formed,Coordination.exactUpapada.iff_spec]
  change (Coordination.Compatible (governor x).context ∧
    (x.left,x.head) ∈ (governor x).upapadaOf) ∧ plan x = plan x ↔ _
  rw [u]
  constructor
  · rintro ⟨⟨⟨d,_,a,b⟩,g,l⟩,_⟩
    exact ⟨g,l,d,a,b⟩
  · rintro ⟨g,l,d,a,b⟩
    exact ⟨⟨⟨d,.inl l,a,b⟩,g,l⟩,rfl⟩

def internal (x : Input) : RootChanges.Internal :=
  let c := if ending x == .seventh then RootChanges.GrCase.seventh else .fifth
  let n := match x.number with
    | .sg => RootChanges.Number.sg | .du => .du | .pl => .pl
  ⟨.sup c n,if formed x then .pratipadika else .external,.luk⟩

def leftStem (x : Input) :=
  if RootChanges.internalLuk (internal x) then x.noun.key
  else x.noun.key ++ B063.sup (if place x then .loc else .abl) x.number

-- connects: Panini.Certified.Coordination | Panini.Certified.RootChanges | loss_iff | It is the compulsory compound plan that makes this very suP internal.
theorem loss_iff (x : Input) : RootChanges.internalLuk (internal x) = true ↔ Domain x := by
  rw [RootChanges.exactInternal.iff_spec]
  by_cases h : Domain x <;> simp [RootChanges.internalSpec,internal,formation,h]

theorem left_eq (x : Input) (d : Domain x) : leftStem x = x.noun.key := by
  simp [leftStem,loss_iff,d]

/-! ### The competing contours

Only the surviving affix has a vowel in this derivative. Its default
pitch therefore supplies the lexical accent of the entire right member.
We recover it under 139 and test both narrower prescriptions against
the same two members. -/

def stress : RootFormation.Query RootFormation.Accent (List B032.Marked) :=
  ⟨⟨cut.following.sounds.map B032.Sound.vowel,false,false⟩,[(.vowel 'a',some .udatta)]⟩

def lexical : FinalAccent.Pitch :=
  if RootFormation.run (RootFormation.marked .udatta) stress then .high else .low

theorem lexical_eq : lexical = .high := by
  have h : RootFormation.run (RootFormation.marked .udatta) stress = true :=
    (RootFormation.exactAcute.iff_spec _).mpr (.inr ⟨[],'a',[],rfl,rfl⟩)
  exact if_pos h

def frame (x : Input) : FinalAccent.Frame :=
  {left := ⟨leftStem x,{lexical := .low},
      List.replicate (count (leftStem x) - 1) {lexical := .low}⟩
   right := ⟨right,{lexical},[]⟩
   kind := if RootChanges.internalLuk (internal x) then .tatpurusa else .other
   upapada := ClassMarkers.designate (mention x)
   rightAffix := if grant x then some (.other "ḍa") else none}

def preserves (x : Input) :=
  FinalAccent.run .natural FinalAccent.derivative ⟨frame x,FinalAccent.score (frame x) .natural⟩

-- connects: Panini.Certified.RootChanges | Panini.Certified.FinalAccent | preserves_iff | The right derivative retains its own accent only in a successfully assembled upapada tatpuruṣa before the two exceptions.
theorem preserves_iff (x : Input) : preserves x = true ↔ Domain x := by
  rw [preserves,FinalAccent.exactDerivative.iff_spec]
  by_cases d : Domain x
  · have u := (designation x).mpr ⟨d.1,d.2.1⟩
    simp [FinalAccent.Assign,FinalAccent.pattern_iff,FinalAccent.Connected,frame,
      loss_iff,d,u,grant_iff,d.1]
  · simp [FinalAccent.Assign,FinalAccent.Connected,frame,loss_iff,d]

def toTone : FinalAccent.Pitch → B132.Tone
  | .high => .udatta | .low => .low | .svarita => .svarita

def prior (x : Input) := (FinalAccent.score (frame x) .natural).map toTone

def size (n : Noun) := count n.key

theorem enough (n : Noun) : 2 ≤ size n := by cases n <;> decide

theorem prior_eq (x : Input) (d : Domain x) : prior x = acute (size x.noun) 0 := by
  simp only [prior,FinalAccent.score,FinalAccent.mute,FinalAccent.Member.all,frame,
    left_eq x d,lexical_eq,List.map_append,List.map_replicate,List.map_cons,List.map_nil]
  cases x.noun <;> rfl

def lengthOf (s : String) : Option CompoundPitch.VowelLength :=
  if s.data.getLast?.any "āīūṝeo".data.contains then some .long else some .short

def boundary (s : String) : CompoundPitch.Boundary :=
  {x := ⟨s,KeeperTone.dim,List.replicate (count s - 1) KeeperTone.dim⟩
   y := ⟨right,⟨.high,.high⟩,[]⟩
   secondAffix := .other "ḍa",root := "jan",finalVowel := lengthOf s}

def firstRequest (s : String) : CompoundPitch.Query :=
  ⟨boundary s,CompoundPitch.score (boundary s) .initial⟩

def initial (s : String) :=
  CompoundPitch.applyPitch .initial false CompoundPitch.beforeJa (firstRequest s)

/-- This condition includes the longer āmalakī even though its proposal loses. -/
def Front (n : Noun) :=
  n = .kuti ∨ n = .sami ∨ n = .amalaki ∨
  n = .kasa ∨ n = .tusa ∨ n = .bhrastra ∨ n = .vata

-- connects: Panini.Certified.StemElisions | Panini.Certified.CompoundPitch | initial_iff | Test the final vowel and lexical exceptions before the actual result of ṭi deletion.
theorem initial_iff (n : Noun) : initial n.key = true ↔ Front n := by
  rw [initial,CompoundPitch.exactBorn.iff_spec]
  simp only [CompoundPitch.Assign,CompoundPitch.realizes_iff,firstRequest,and_true,
    CompoundPitch.Ja,boundary,right_eq,true_and,Front]
  cases n <;> decide

def innerRequest (s : String) : CompoundPitch.Query :=
  ⟨boundary s,List.replicate (count s - 2) .low ++ [.high,.low,.low]⟩

def inner (s : String) := CompoundPitch.beforeEnd (innerRequest s)

theorem first_size (n : Noun) : (boundary n.key).x.all.length = size n := by
  simp only [CompoundPitch.Member.all,boundary,List.length_cons,List.length_replicate]
  have h := enough n
  unfold size at *
  omega

-- connects: Panini.Certified.StemElisions | Panini.Certified.CompoundPitch | inner_iff | The penultimate placement requires a nonempty low prefix inside the member preceding derived ja.
theorem inner_iff (n : Noun) : inner n.key = true ↔ 3 ≤ size n := by
  rw [inner,CompoundPitch.exactPenult.iff_spec]
  simp only [CompoundPitch.BeforeEndSpec,innerRequest,first_size]
  constructor
  · rintro ⟨_,l,_,_,pos,s,_⟩
    omega
  · intro h
    refine ⟨right_eq,List.replicate (size n - 2) .low,[.low],rfl,?_,?_,?_,?_⟩
    · rw [List.length_replicate]
      omega
    · rw [List.length_replicate]
      omega
    · simp
    · exact ⟨rfl,by simp⟩

theorem first_contour (n : Noun) :
    (firstRequest n.key).tones.map KeeperTone.tone = acute 0 (size n) := by
  cases n <;> rfl

theorem inner_contour (n : Noun) :
    (innerRequest n.key).tones.map KeeperTone.tone = acute (size n - 2) 2 := by
  simp only [innerRequest,List.map_append,List.map_replicate]
  rfl

def selected (x : Input) : Pattern :=
  let s := leftStem x
  if inner s then (innerRequest s).tones.map KeeperTone.tone
  else if initial s then (firstRequest s).tones.map KeeperTone.tone
  else prior x

/-- Exclusive evidence by the number of vowels and lexical identity.
The final two lows of the penultimate reading cover one vowel on each
side of the compound joint. -/
def Contour (n : Noun) (p : Pattern) :=
  (3 ≤ size n ∧ p = acute (size n - 2) 2) ∨
  (size n < 3 ∧ Front n ∧ p = acute 0 (size n)) ∨
  (size n < 3 ∧ ¬Front n ∧ p = acute (size n) 0)

theorem priority (x : Input) (d : Domain x) (p : Pattern) :
    p = selected x ↔ Contour x.noun p := by
  by_cases h : 3 ≤ size x.noun
  · simp [selected,left_eq x d,inner_iff,h,inner_contour,Contour,Nat.not_lt.mpr h]
  · by_cases f : Front x.noun <;>
      simp [selected,left_eq x d,inner_iff,h,initial_iff,f,first_contour,prior_eq x d,
        Contour,Nat.lt_of_not_ge h]

def word (n : Noun) := n.key ++ "ja"

theorem peak (n : Noun) (p : Pattern) (h : Contour n p) :
    p.length = count (word n) ∧ p.idxOf .udatta < count (word n) ∧ p.count .udatta = 1 := by
  have w : count (word n) = size n + 1 := by cases n <;> rfl
  rw [w]
  rcases h with ⟨k,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
  all_goals
    rw [(B132.one_peak ..).1,(B132.one_peak ..).2.1,(B132.one_peak ..).2.2]
    omega

def render (x : Input) (p : Pattern) :=
  String.mk (KeeperTone.writeAt (leftStem x ++ right).data (p.idxOf .udatta))

-- connects: Panini.Whole.KeeperTone | Panini.Certified.StemElisions | written | Locate the winning high vowel in the actual joined IAST text after the jan cut, leaving every other letter intact.
theorem written (x : Input) (d : Domain x) (p : Pattern) (h : Contour x.noun p) (w : String) :
    w = render x p ↔ Printed (word x.noun) (p.idxOf .udatta) w := by
  rw [render,left_eq x d,right_eq]
  change w = String.mk (KeeperTone.writeAt (word x.noun).data _) ↔ _
  constructor
  · rintro rfl
    obtain ⟨l,v,r,q,a,b⟩ := KeeperTone.seat _ _ (peak _ _ h).2.1
    refine ⟨l,v,r,q,a,b,?_⟩
    rw [← b,q]
    exact KeeperTone.write_split l r v a
  · rintro ⟨l,v,r,q,a,b,z⟩
    apply String.ext
    rw [← b,q,z,KeeperTone.write_split l r v a]

def run (x : Input) : List (Pattern × String) :=
  if preserves x then [(selected x,render x (selected x))] else []

def Reading (x : Input) (p : Pattern) (w : String) :=
  Domain x ∧ Contour x.noun p ∧ Printed (word x.noun) (p.idxOf .udatta) w

-- connects: Panini.Certified.Tense | Panini.Certified.CompoundPitch | sound_complete | From the past event and case relation recover exactly the licensed accent and spelling, including all rejection branches.
-- connects: Panini.Certified.Coordination | Panini.Certified.FinalAccent | sound_complete | The nonfinite tatpuruṣa licenses the background kṛt accent against which the two exceptions are resolved.
-- connects: Panini.Certified.RootFormation | Panini.Certified.FinalAccent | sound_complete | The only vowel remaining in the kṛt member is the initial vowel of audible a.
-- connects: Panini.Certified.CompoundPitch | Panini.Certified.FinalAccent | sound_complete | Count blocks the long-final proposal and both special placements displace the kṛt pitch.
theorem sound_complete (x : Input) (p : Pattern) (w : String) :
    (p,w) ∈ run x ↔ Reading x p w := by
  by_cases d : Domain x
  · have h := (priority x d _).mp rfl
    simp only [run,preserves_iff,d,if_true,List.mem_singleton,Prod.mk.injEq,
      Reading,true_and,← priority x d]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,(written x d _ h _).mp rfl⟩
    · rintro ⟨rfl,t⟩
      exact ⟨rfl,(written x d _ h _).mpr t⟩
  · simp [run,preserves_iff,d,Reading]

theorem progress (x : Input) (d : Domain x) :
    (selected x,render x (selected x)) ∈ run x := by
  simp [run,preserves_iff,d]

def grammar : Pass Input Pattern String where
  accepts := Domain
  allows := Reading
  run := run
  checked := sound_complete
  progress x := by
    constructor
    · intro d
      exact ⟨_,_,(sound_complete ..).mp (progress x d)⟩
    · rintro ⟨_,_,d,_⟩
      exact d

theorem language (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Domain x ∧
      ((3 ≤ size x.noun ∧ Printed (word x.noun) (size x.noun - 2) w) ∨
       (size x.noun < 3 ∧ Front x.noun ∧ Printed (word x.noun) 0 w) ∨
       (size x.noun < 3 ∧ ¬Front x.noun ∧ Printed (word x.noun) (size x.noun) w)) := by
  rw [grammar.realizes]
  change (∃ p, Reading x p w) ↔ _
  constructor
  · rintro ⟨_,d,(⟨k,rfl⟩|⟨k,f,rfl⟩|⟨k,f,rfl⟩),t⟩
    · exact ⟨d,.inl ⟨k,by rwa [(B132.one_peak ..).2.1] at t⟩⟩
    · exact ⟨d,.inr (.inl ⟨k,f,by rwa [(B132.one_peak ..).2.1] at t⟩)⟩
    · exact ⟨d,.inr (.inr ⟨k,f,by rwa [(B132.one_peak ..).2.1] at t⟩)⟩
  · rintro ⟨d,(⟨k,t⟩|⟨k,f,t⟩|⟨k,f,t⟩)⟩
    · exact ⟨_,d,.inl ⟨k,rfl⟩,by rwa [(B132.one_peak ..).2.1]⟩
    · exact ⟨_,d,.inr (.inl ⟨k,f,rfl⟩),by rwa [(B132.one_peak ..).2.1]⟩
    · exact ⟨_,d,.inr (.inr ⟨k,f,rfl⟩),by rwa [(B132.one_peak ..).2.1]⟩

/-- A fixed number of finite scans over the interval, expression and
dependency lists, followed by at most three contour checks and structural
recursion on the characters of the joined stem. No feedback or fuel. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  unfold run
  split <;> simp

theorem displaced (x : Input) (d : Domain x) (k : 3 ≤ size x.noun) :
    selected x ≠ (firstRequest (leftStem x)).tones.map KeeperTone.tone ∧
    selected x ≠ prior x := by
  rw [left_eq x d,first_contour,prior_eq x d]
  have h := (priority x d _).mpr (.inl ⟨k,rfl⟩)
  rw [← h]
  exact ⟨B132.different_sites (by omega),B132.different_sites (by omega)⟩

def sample (n : Noun) (r : CaseAssignment.Role := .locus) : Input :=
  {noun := n,genus := false,arg := ⟨⟨7,2,r⟩,[]⟩,
   time := ⟨40,30,20,⟨29,some 5⟩,[]⟩,links := [(2,7)]}

theorem examples :
    grammar.outputs (sample .kuti) = ["kúṭīja"] ∧
    grammar.outputs (sample .kasa) = ["kā́śaja"] ∧
    grammar.outputs (sample .upasara) = ["upasáraja"] ∧
    grammar.outputs (sample .amalaki) = ["āmalákīja"] ∧
    grammar.outputs (sample .dagdha) = ["dagdhajá"] := by decide

/-- Predicted accent on the source constructions of 3.2.98. -/
theorem source_examples :
    grammar.outputs (sample .buddhi .source) = ["buddhijá"] ∧
    grammar.outputs (sample .samskara .source) = ["saṃskā́raja"] := by decide

theorem controls :
    "ā́malakīja" ∉ grammar.outputs (sample .amalaki) ∧
    "āmalakījá" ∉ grammar.outputs (sample .amalaki) ∧
    "dágdhaja" ∉ grammar.outputs (sample .dagdha) ∧
    grammar.outputs {sample .asva .source with genus := true} = [] ∧
    grammar.outputs {sample .kuti with finite := [7]} = [] ∧
    grammar.outputs {sample .upasara with links := [(7,2)]} = [] ∧
    grammar.outputs {sample .kuti with root := .yaj} = [] ∧
    grammar.outputs {sample .kuti with arg := ⟨⟨7,2,.locus⟩,[⟨⟨7,2,.locus⟩,some .krt⟩]⟩} = [] ∧
    grammar.outputs {sample .kuti with time := ⟨40,30,20,⟨29,some 5⟩,[⟨33,none⟩]⟩} = [] := by
  decide

end Panini.Whole.RiderTone
