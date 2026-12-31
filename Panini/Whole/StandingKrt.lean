import Panini.Whole.KrtRole
import Panini.Whole.Retention
import Panini.Whole.LastContact
import Panini.Certified.KrtQualifications
import Panini.Certified.ClassMarkers
import Panini.Certified.StemChanges
import Panini.Certified.VrddhiBases
import Panini.Certified.Sandhi
import Panini.Derivation.Markers
import Panini.Derivation.ObjectRoots
import Panini.Grammar.Phonemes

/-!
# The rising of mice and the giver of a blanket

The split reading of 3.2.4 lets a *prefixed* sthā take ka in the
action sense. An actor of that action can supply the genitive. For a
giver, the corresponding role is the thing given. Bare dā takes ka
instead of aṇ by 3.2.3. With sam, the aṇ proposal survives. The audible
a alone cannot predict deletion of the root vowel. The two developments
of the rising nouns reflect the optional dental loss of LastContact.

* Kāśikā on the exception and its prefixed control, kambalada and
  vaḍavāsandāya (using the homorganic nasal in our spelling)
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.3.htm
* Kāśikā's ākhūttha and śalabhottha, Tattvabodhinī on compulsory
  compounding and on the two edits to ud-sthā, and Mahābhāṣya's śyenottha
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.4.htm
  https://sanskritvidya.com/panini/3/2/4
* Kṛt participant genitive, the general option and the upapada requirement
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.65.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.8.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.19.htm
* Internal suP, ā deletion, yuk, then the two kinds of vocalic contact
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.64.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.33.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.87.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
* The consonant order follows LastContact, with no earlier doubling.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.61.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.65.htm

Input fixes the root, prefix, participant identity and lexical reading.
The participant is the actor of intransitive rising or the intended
object of giving. We test the directed relation, reading, prior expressions
and finite occurrences, and derive the *internal* genitive under the kṛt
analysis. This is a consistency check of the compound constituents, not
an assertion that ordinary finite dadāti governs a genitive. The head
has the nominal status of a potential nominative in the comparison with
2.2.8. No agentive sthā, genitive exception, case retention by abuse or
kinship, other prefixes, independent free phrase generation, outer case
ending or pitch. Homorganic san- before d is ObjectRoots' allomorph.
The retained t-th-th cluster and uncited gift/prefix combinations are
predictions of the stated fragment. ObjectRoots omits prefixed action
nouns and assumes a ready first member. LastContact assumes the verbal
skeleton and lacks the preceding nominal and its vowel junction.
-/

namespace Panini.Whole.StandingKrt

open Batch Certified Derivation
open B063 (Count)
open CaseAssignment (Expression)
open Coordination (Plan)

inductive Animal where
  | mouse | locust | hawk
  deriving DecidableEq

def body : Animal → String
  | .mouse => "ākh" | .locust => "śalabh" | .hawk => "śyen"

def finalV : Animal → Sound
  | .mouse => .u | _ => .a

inductive Gift where
  | cloth | mare
  deriving DecidableEq

def Gift.name : Gift → String
  | .cloth => "kambala" | .mare => "vaḍavā"

inductive Scene where
  | rise (n : Animal)
  | give (g : Gift) (withSam : Bool)
  deriving DecidableEq

def noun : Scene → String
  | .rise n => body n ++ (if finalV n = .u then "u" else "a")
  | .give g _ => g.name

def prefixes : Scene → List String
  | .rise _ => ["ud"] | .give _ true => ["sam"] | .give _ false => []

def root : Scene → String
  | .rise _ => "sthā" | .give .. => "dā"

def relation : Scene → AgentNouns.Link
  | .rise _ => .agent | .give .. => .object

def target : Scene → AgentNouns.Meaning
  | .rise _ => .action | .give .. => .agent

structure Input where
  scene : Scene
  meaning : AgentNouns.Meaning
  event : Nat
  member : Nat
  links : List (Nat × Nat)
  otherParticipant : Nat := 0
  finite : List Nat := []
  prior : List Expression := []
  number : Count := .sg

def Linked (x : Input) := (x.member,x.event) ∈ x.links

def word (x : Input) : ClassMarkers.Word := ⟨x.member,noun x.scene,.sixth⟩

/-- The governing locative refers either to sup or to the object. The
sixth case hypothesis is checked against the selected derivative below. -/
def mention (x : Input) : ClassMarkers.Environment :=
  let r : Catalog.Ref := match x.scene with
    | .rise _ => ⟨3,2,4⟩ | .give .. => ⟨3,2,1⟩
  ⟨r,x.event,[⟨.seventh,[word x]⟩],x.links,("upapada",word x)⟩

theorem directed (x : Input) :
    ClassMarkers.designate (mention x) = true ↔ Linked x := by
  have scope : Obligation.AfterHeading (mention x).rule := by
    apply (Obligation.inScope_iff _).mp
    cases h : x.scene <;> simp only [mention,h] <;> rfl
  rw [ClassMarkers.exactUpapada.iff_spec]
  exact ⟨fun h => h.2.2.1,fun h => ⟨scope,rfl,h,⟨.seventh,[word x]⟩,
    List.mem_cons_self,rfl,List.mem_cons_self⟩⟩

def frame (x : Input) : AgentNouns.Frame :=
  {base := .root (root x.scene),last := "ā",prep := prefixes x.scene,
   word := noun x.scene,meaning := x.meaning,
   link := if ClassMarkers.designate (mention x) then relation x.scene else .absent}

inductive Affix where
  | ka | an
  deriving DecidableEq

def citation : Affix → List B008.Phone
  | .ka => [.c (.stop .velar .voiceless),B008.oral .a]
  | .an => [B008.oral .a,.c (.stop .retroflex .nasal)]

def attached (x : Input) (a : Affix) :=
  AgentNouns.attach (frame x) (Markers.spell (citation a))

def broad (x : Input) := KrtQualifications.objectAn (attached x .an)
def bare (x : Input) := AgentNouns.longA (attached x .ka)
def further (x : Input) := KrtQualifications.standing (attached x .ka)

/-- The general object proposal faces the ā exception first. The split
prescription also works with a participant outside the object domain. -/
def choose (x : Input) : Option Affix :=
  if broad x then (if bare x then some .ka else some .an)
  else if further x then some .ka else none

def winner : Scene → Affix
  | .give _ true => .an | _ => .ka

def Related (x : Input) := Linked x ∧ x.meaning = target x.scene

-- connects: Panini.Certified.ClassMarkers | Panini.Certified.AgentNouns | grants | The designated participant of the action passes the directed test but does not license the ordinary object exception.
-- connects: Panini.Certified.AgentNouns | Panini.Certified.KrtQualifications | grants | An unprefixed gift supports the overlapping aṇ and ka proposals. For rising only the independent action rule survives.
theorem grants (x : Input) :
    (broad x = true ↔ Related x ∧ relation x.scene = .object) ∧
    (bare x = true ↔ Related x ∧ prefixes x.scene = []) ∧
    (further x = true ↔ Related x ∧ winner x.scene = .ka) := by
  have k : AgentNouns.Takes (attached x .ka) "ka" :=
    ⟨_,rfl,(AgentNouns.formation_iff ..).mpr rfl⟩
  have a : AgentNouns.Takes (attached x .an) "aṇ" :=
    ⟨_,rfl,(AgentNouns.formation_iff ..).mpr rfl⟩
  simp only [broad,bare,further,KrtQualifications.exactObjectAn.iff_spec,
    AgentNouns.exactLongA.iff_spec,KrtQualifications.exactStanding.iff_spec,
    KrtQualifications.ObjectAn,AgentNouns.LongASpec,KrtQualifications.Standing,
    AgentNouns.Object,AgentNouns.Plain,k,a,and_true]
  cases h : x.scene with
  | rise n =>
    by_cases l : Linked x <;>
      simp [Related,attached,AgentNouns.attach,frame,directed,h,l,relation,target,
        prefixes,root,winner]
  | give g b =>
    cases b <;> by_cases l : Linked x <;>
      simp [Related,attached,AgentNouns.attach,frame,directed,h,l,relation,target,
        prefixes,root,winner]

theorem selection (x : Input) (a : Affix) :
    choose x = some a ↔ Related x ∧ a = winner x.scene := by
  have g := grants x
  by_cases h : Related x
  · cases s : x.scene with
    | rise n =>
      simp [s,h,winner,relation,prefixes] at g
      simp [choose,g,h,winner,eq_comm]
    | give z b =>
      cases b <;> simp [s,h,winner,relation,prefixes] at g <;>
        simp [choose,g,h,winner,eq_comm]
  · simp [h] at g
    simp [choose,g,h]

def log (k : Affix) := Markers.parse (.affix false false) (citation k)
def residue (k : Affix) := (Markers.spell (Markers.audible (log k))).toList
def lost (k : Affix) := (Markers.spell (Markers.deleted (log k))).toList

theorem audible (k : Affix) : residue k = ['a'] := by cases k <;> rfl

/-! The proposed reference fixes an actual slot. The action is
specified, while the giver receives the default agent denotation. -/

def seat : Scene → KrtRole.Seat
  | .rise _ => .actor | .give .. => .patient

def denotation : Scene → Absolutives.Denoted
  | .rise _ => .action | .give .. => .agent

def participant (x : Input) : CaseAssignment.Slot :=
  ⟨x.event,x.member,match x.scene with | .rise _ => .agent | .give .. => .object⟩

def Fresh (x : Input) := CaseAssignment.Unexpressed ⟨participant x,x.prior⟩

def context (x : Input) (k : Affix) : KrtRole.Frame :=
  let rising := seat x.scene == .actor
  {family := .ordinary (if k = .ka then 1 else 2)
      (if rising then some .action else none) .none .other,
   verb := {key := if rising then .stha else .other,pre := prefixes x.scene},
   stem := root x.scene, valency := if rising then .intransitive else .objectIntended,
   event := x.event, actor := if rising then x.member else x.otherParticipant,
   patient := if rising then x.otherParticipant else x.member,
   ending := residue k,prior := x.prior}

def genitive (x : Input) (k : Affix) :=
  decide ((denotation x.scene,B063.Case.gen) ∈
    KrtRole.choices (context x k) (seat x.scene) x.number)

theorem genitive_iff (x : Input) (k : Affix) :
    genitive x k = true ↔ Fresh x := by
  rw [genitive,decide_eq_true_eq,KrtRole.genitive_iff]
  cases h : x.scene <;>
    simp [KrtRole.Meaning,KrtRole.Reading,KrtRole.Present,KrtRole.Genitive,KrtRole.Free,
      KrtRole.Restored,KrtRole.OpenHead,KrtRole.Gerundive,KrtRole.Live,
      KrtRole.Seat.denotes,KrtRole.slot,context,h,seat,denotation,audible,Fresh,participant]

def operands (x : Input) : Coordination.Pair :=
  ⟨⟨x.member,noun x.scene,some .gen⟩,⟨x.event,root x.scene,some .nom⟩,x.links⟩

def governor (x : Input) (k : Affix) : Coordination.Governor :=
  ⟨⟨operands x,x.finite⟩,if choose x == some k && genitive x k
    then [(x.member,x.event)] else []⟩

def joined (x : Input) := Plan.join .tatpurusa [x.member,x.event]
def separate (x : Input) := Plan.separate [x.member,x.event]

def Domain (x : Input) :=
  Related x ∧ Fresh x ∧ x.member ≠ x.event ∧
    x.member ∉ x.finite ∧ x.event ∉ x.finite

-- connects: Panini.Whole.KrtRole | Panini.Certified.Coordination | formation | Check the proposed genitive against the denotation and expression history before enforcing a nonfinite obligatory join.
theorem formation (x : Input) (k : Affix) (p : Plan) :
    Coordination.regular ⟨governor x k,p⟩ = true ↔
      Domain x ∧ k = winner x.scene ∧ p = joined x := by
  have e : (x.member,x.event) ∈ (governor x k).upapadaOf ↔
      (Related x ∧ k = winner x.scene) ∧ Fresh x := by
    simp [governor,genitive_iff,selection]
  rw [Coordination.exactUpapada.iff_spec]
  change (Coordination.Compatible (governor x k).context ∧
    (x.member,x.event) ∈ (governor x k).upapadaOf) ∧ p = joined x ↔ _
  rw [e]
  constructor
  · rintro ⟨⟨⟨d,_,n,v⟩,⟨r,h⟩,f⟩,j⟩
    exact ⟨⟨r,f,d,n,v⟩,h,j⟩
  · rintro ⟨⟨r,f,d,n,v⟩,h,j⟩
    exact ⟨⟨⟨d,.inl r.1,n,v⟩,⟨r,h⟩,f⟩,j⟩

def general (x : Input) (p : Plan) :=
  CompoundLimits.propose .optional (fun _ => true)
    ⟨{pair := operands x, relation := if seat x.scene = .actor then .agent else .object},p⟩

-- connects: Panini.Certified.CompoundLimits | Panini.Certified.Coordination | compulsory | The ordinary genitive proposal would admit the separate analysis. The specific upapada construction removes it for the same pair.
theorem compulsory (x : Input) (h : Domain x) :
    general x (separate x) = true ∧
    Coordination.regular ⟨governor x (winner x.scene),separate x⟩ = false ∧
    Coordination.regular ⟨governor x (winner x.scene),joined x⟩ = true := by
  refine ⟨?_,?_,(formation ..).mpr ⟨h,rfl,rfl⟩⟩
  · apply (CompoundLimits.exactGeneral.iff_spec _).mpr
    exact ⟨⟨⟨h.2.2.1,⟨_,rfl⟩,⟨_,rfl⟩,.inl h.1.1⟩,rfl⟩,.inl rfl⟩
  · simp [← Bool.not_eq_true,formation,separate,joined]

def site (x : Input) : Retention.Site :=
  {left := noun x.scene,right := root x.scene,n := x.number}

theorem lost_case (x : Input) : Retention.choices (site x) = [none] := by
  apply Retention.only_luk _ rfl
  intro h
  have k := h.2.1
  simp [site,WordJoins.Relation] at k

abbrev Piece := Scene × Affix

def start (x : Input) : List (Plan × Piece) :=
  match choose x with
  | none => []
  | some k =>
    if Coordination.regular ⟨governor x k,joined x⟩ &&
        (Retention.choices (site x)).contains none then
      [(joined x,x.scene,k)] else []

-- connects: Panini.Certified.Coordination | Panini.Whole.Retention | start_eq | The internal genitive at the original number has a single luk output under the obligatory compound analysis.
theorem start_eq (x : Input) (h : Domain x) :
    start x = [(joined x,x.scene,winner x.scene)] := by
  have e := (selection x (winner x.scene)).mpr ⟨h.1,rfl⟩
  simp [start,e,(compulsory x h).2.2,lost_case]

theorem blocked (x : Input) (h : ¬Domain x) : start x = [] := by
  unfold start
  cases choose x <;> simp [formation,h]

def first : Pass Input Plan Piece where
  accepts := Domain
  allows x p m := Domain x ∧ p = joined x ∧ m = (x.scene,winner x.scene)
  run := start
  checked := by
    intro x p m
    by_cases h : Domain x
    · simp [start_eq x h,h]
    · simp [blocked x h,h]
  progress x := ⟨fun h => ⟨_,_,h,rfl,rfl⟩,fun ⟨_,_,h⟩ => h.1⟩

/-! Root editing and the two seams of the compound. -/

def beginning : Scene → List Char
  | .rise _ => ['s','T'] | .give .. => ['d']

def marks (a : Affix) := (lost a).map fun c => if c = 'ṇ' then 'R' else c

def classification (k : Affix) : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,markers := lost k,out := [.ardhadhatuka]}

def edge (s : Scene) (k : Affix) (b : List Char) : StemChanges.Edge :=
  ⟨beginning s,'A',
    {tag := .other,sounds := residue k,marks := marks k,
     secondary := Absolutives.assigns (classification k) .ardhadhatuka},b⟩

def augment (s : Scene) (k : Affix) (b : List Char) : VrddhiBases.Verb :=
  {key := root s,stem := beginning s,final := 'A',preverbs := prefixes s,
   affix := ⟨.krt,marks k,if k = .ka then "ka" else "aR"⟩,out := b}

-- connects: Panini.Certified.StemChanges | Panini.Certified.VrddhiBases | effects | Parse the two suffixes with identical residues. An arbitrary proposed base satisfies exactly its winner's operation.
theorem effects (s : Scene) (k : Affix) (b : List Char) :
    (StemChanges.aLopa (edge s k b) = true ↔ k = .ka ∧ b = beginning s) ∧
    (VrddhiBases.longARun (augment s k b) = true ↔
      k = .an ∧ b = beginning s ++ ['A','y']) := by
  have cl : Absolutives.assigns (classification k) .ardhadhatuka = true := by
    apply (Absolutives.exactRemainder.iff_spec _).mpr
    cases k <;> exact ⟨rfl,rfl,by decide,rfl⟩
  have on : StemChanges.Begins (· ∈ StemChanges.vowels) (edge s k b).following :=
    ⟨'a',[],audible k,by decide⟩
  have label : marks k = if k = .ka then ['k'] else ['R'] := by cases k <;> rfl
  rw [StemChanges.exactALopa.iff_spec,VrddhiBases.exactLongA.iff_spec]
  simp only [StemChanges.ALopa,on]
  simp only [StemChanges.Marked,edge,cl,label,
    VrddhiBases.LongA,VrddhiBases.CinKrt,VrddhiBases.Ny,VrddhiBases.Effect,augment]
  cases k <;> simp

def head (s : Scene) (k : Affix) :=
  let b := beginning s
  let y := b ++ ['A','y']
  if StemChanges.aLopa (edge s k b) then b ++ residue k
  else if VrddhiBases.longARun (augment s k y) then y ++ residue k else []

theorem head_eq (s : Scene) (k : Affix) :
    head s k = beginning s ++ (if k = .ka then ['a'] else ['A','y','a']) := by
  unfold head
  simp only [(effects ..).1,(effects ..).2,audible]
  cases k <;> simp

open Sandhi (basic uu)

def window (n : Animal) (out : List Sandhi.Letter) : Sandhi.Window :=
  ⟨basic (finalV n),basic .u,true,out⟩

def front (n : Animal) :=
  body n ++ (if Sandhi.homogeneous (window n [uu]) then "ū"
    else if Sandhi.basicGuna (window n [basic .o]) then "o" else "")

/-- Independent spelling of the left member through the junction. -/
def fused (n : Animal) := body n ++ (if finalV n = .u then "ū" else "o")

theorem fusion (n : Animal) :
    front n = fused n := by
  have same : Sandhi.homogeneous (window n [uu]) = true ↔ finalV n = .u := by
    rw [Sandhi.exactHomogeneous.iff_spec]
    cases n <;> simp [Sandhi.Homogeneous,Sandhi.Family,window,finalV,basic,
      Sandhi.Letter.base,B126.Phone.radical,Sandhi.aa,uu]
  have grade : Sandhi.basicGuna (window n [basic .o]) = true ↔ finalV n = .a := by
    rw [Sandhi.exactGuna.iff_spec]
    cases n <;> simp [Sandhi.Guna,Sandhi.A,Sandhi.Graded,Sandhi.gunaRows,window,
      finalV,basic,Sandhi.Letter.base,B126.Phone.radical]
  simp only [front,fused,same,grade]
  cases n <;> rfl

/-- The u at the head of the LastContact window is the original
prefix vowel. It has already contributed to the joint vowel on the
left. Emit only the rest of that window after the contracted span. -/
def spell (n : Animal) (sounds : List Sound) :=
  front n ++ Integration.Nasal.spell (sounds.tail.map B163.Phone.listed)

def dental (n : Animal) (b : List Char) : List String :=
  match b.mapM Grammar.Phonemes.readSound? with
  | some (initial :: next :: rest) =>
    (LastContact.grammar.outputs ⟨some "ud",true,.stand,initial,next,rest⟩).map (spell n)
  | _ => []

def dentalWords (n : Animal) := [fused n ++ "tththa",fused n ++ "ttha"]

-- connects: Panini.Certified.Sandhi | Panini.Whole.LastContact | both | A single nominal–prefix contraction survives either treatment of the new dental. No second u is pronounced.
theorem both (n : Animal) : dental n ['s','T','a'] = dentalWords n := by
  let q : LastContact.Request := ⟨some "ud",true,.stand,.s,.th,[.a]⟩
  have h : LastContact.Domain q :=
    ⟨rfl,rfl,rfl,.inl ⟨rfl,rfl,[],rfl⟩⟩
  have r : (['s','T','a'].mapM Grammar.Phonemes.readSound?) =
      some [Sound.s,.th,.a] := rfl
  unfold dental
  rw [r]
  change (LastContact.grammar.outputs q).map (spell n) = _
  rw [LastContact.outputs q h]
  simp only [List.map_cons,List.map_nil,spell,fusion]
  rfl

def giftPrefix (sam : Bool) :=
  (ObjectRoots.preverbs .da (if sam then [.sam] else [])).getD ""

def words (s : Scene) (k : Affix) : List String :=
  match s with
  | .rise n => dental n (head s k)
  | .give g sam =>
    (Grammar.Phonemes.slpToIAST? (String.mk (head s k))).toList.map
      fun h => g.name ++ giftPrefix sam ++ h

def giftWord (g : Gift) (sam : Bool) (k : Affix) :=
  g.name ++ (if sam then "san" else "") ++ (if k = .ka then "da" else "dāya")

def Output (s : Scene) (k : Affix) (w : String) : Prop :=
  match s with
  | .rise n => k = .ka ∧ (w = fused n ++ "tththa" ∨ w = fused n ++ "ttha")
  | .give g sam => w = giftWord g sam k

/-- The dental adapter accepts the listed sounds of stha. It will
not silently replace the long ā of a hypothetical sthāya by a. -/
theorem rising (n : Animal) (k : Affix) :
    words (.rise n) k = if k = .ka then dentalWords n else [] := by
  unfold words
  rw [head_eq]
  cases k
  · exact both n
  · rfl

theorem giving (g : Gift) (sam : Bool) (k : Affix) :
    words (.give g sam) k = [giftWord g sam k] := by
  unfold words
  rw [head_eq]
  cases sam <;> cases k <;> rfl

-- connects: Panini.Certified.StemChanges | Panini.Whole.LastContact | words_iff | Only the edited sthā with the short suffix residue reaches this dental adapter. The two compound seams use the same ud.
theorem words_iff (s : Scene) (k : Affix) (w : String) :
    w ∈ words s k ↔ Output s k w := by
  cases s with
  | rise n => cases k <;> simp [rising,dentalWords,Output]
  | give g sam => simp [giving,Output]

def Ready (s : Scene) (k : Affix) : Prop :=
  match s with | .rise _ => k = .ka | .give .. => True

def second : Pass Piece Unit String where
  accepts m := Ready m.1 m.2
  allows m _ w := Output m.1 m.2 w
  run m := (words m.1 m.2).map fun w => ((),w)
  checked := by
    rintro ⟨s,k⟩ ⟨⟩ w
    simp [words_iff]
  progress := by
    rintro ⟨s,k⟩
    cases s <;> simp [Ready,Output]

theorem feeds : first.Feeds second := by
  intro x p m h
  change Domain x ∧ p = joined x ∧ m = (x.scene,winner x.scene) at h
  rw [h.2.2]
  change Ready x.scene (winner x.scene)
  cases x.scene <;> simp [Ready,winner]

def grammar := first.chain second feeds

def Realizes (x : Input) (w : String) :=
  Domain x ∧ match x.scene with
    | .rise n => w = fused n ++ "tththa" ∨ w = fused n ++ "ttha"
    | .give g sam => w = g.name ++ (if sam then "sandāya" else "da")

-- connects: Panini.Certified.KrtQualifications | Panini.Whole.LastContact | sound_complete | An action with the actor genitive reaches precisely the two dental readings after the prefix junction.
-- connects: Panini.Certified.AgentNouns | Panini.Certified.VrddhiBases | sound_complete | The bare long-ā exception blocks yuk on the same object grant that allows it after sam.
theorem sound_complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Realizes x w := by
  rw [grammar.realizes]
  change (∃ t : Plan × Piece × Unit,
    (Domain x ∧ t.1 = joined x ∧ t.2.1 = (x.scene,winner x.scene)) ∧
      Output t.2.1.1 t.2.1.2 w) ↔ _
  have reduced : Realizes x w ↔ Domain x ∧ Output x.scene (winner x.scene) w := by
    unfold Realizes
    cases x.scene with
    | rise n => simp [Output,winner]
    | give g sam => cases sam <;> simp [Output,winner,giftWord,String.append_assoc]
  rw [reduced]
  constructor
  · rintro ⟨⟨p,m,_⟩,⟨d,_,e⟩,a⟩
    change m = (x.scene,winner x.scene) at e
    subst m
    exact ⟨d,a⟩
  · rintro ⟨d,a⟩
    exact ⟨⟨_,_,()⟩,⟨d,rfl,rfl⟩,a⟩

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ grammar.outputs x := by
  simp only [grammar.realizes]
  exact (grammar.progress x).trans exists_comm

theorem continues {x : Input} {p : Plan} {m : Piece} (h : (p,m) ∈ start x) :
    ∃ u w, ((p,m,u),w) ∈ grammar.run x :=
  first.continues second feeds h

theorem outputs (x : Input) (h : Domain x) :
    grammar.outputs x = words x.scene (winner x.scene) := by
  rw [grammar,Pass.outputs_chain]
  change (((start x).map Prod.snd).flatMap second.outputs) = _
  rw [start_eq x h]
  simp [second,Pass.outputs,Function.comp_def]

theorem rejected (x : Input) (h : ¬Domain x) : grammar.outputs x = [] := by
  rw [grammar,Pass.outputs_chain]
  change (((start x).map Prod.snd).flatMap second.outputs) = _
  rw [blocked x h]
  rfl

/-- Two acyclic passes. All scans are structural on the supplied lists,
with a single winning derivation before LastContact's two-item filter. -/
theorem bound (x : Input) :
    (grammar.outputs x).length ≤ 2 ∧ (grammar.outputs x).Nodup := by
  by_cases h : Domain x
  · rw [outputs x h]
    cases x.scene with
    | rise n =>
      rw [rising]
      cases n <;> decide
    | give g b => rw [giving]; simp
  · simp [rejected x h]

def sample (s : Scene) : Input :=
  {scene := s,meaning := target s,event := 5,member := 2,links := [(2,5)],number := .pl}

theorem sample_domain (s : Scene) : Domain (sample s) := by
  simp [Domain,Related,Linked,Fresh,CaseAssignment.Unexpressed,sample]

theorem examples :
    grammar.outputs (sample (.rise .mouse)) = ["ākhūtththa","ākhūttha"] ∧
    grammar.outputs (sample (.rise .locust)) = ["śalabhotththa","śalabhottha"] ∧
    grammar.outputs (sample (.rise .hawk)) = ["śyenotththa","śyenottha"] ∧
    grammar.outputs (sample (.give .cloth false)) = ["kambalada"] ∧
    grammar.outputs (sample (.give .mare true)) = ["vaḍavāsandāya"] := by
  simp only [outputs _ (sample_domain _)]
  change words (.rise .mouse) _ = _ ∧ words (.rise .locust) _ = _ ∧
    words (.rise .hawk) _ = _ ∧ words (.give .cloth false) _ = _ ∧
    words (.give .mare true) _ = _
  rw [rising,rising,rising,giving,giving]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem priority :
    let x := sample (.give .cloth false)
    let y := sample (.give .cloth true)
    broad x = true ∧ bare x = true ∧ choose x = some .ka ∧
    broad y = true ∧ bare y = false ∧ choose y = some .an ∧
    grammar.outputs y = ["kambalasandāya"] := by
  dsimp only
  rw [outputs _ (sample_domain _)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    let x := sample (.rise .mouse)
    bare x = false ∧ further x = true ∧
    grammar.outputs {x with meaning := .agent} = [] ∧
    grammar.outputs {x with links := [(5,2)]} = [] ∧
    grammar.outputs {x with finite := [5]} = [] ∧
    grammar.outputs {x with prior := [⟨⟨5,2,.agent⟩,some .krt⟩]} = [] ∧
    ¬ Realizes x "ākhuuttha" ∧ ¬ Realizes x "ākhūdstha" ∧
    ¬ Realizes (sample (.give .cloth false)) "kambaladāya" := by
  dsimp only
  refine ⟨rfl,rfl,rejected _ ?_,rejected _ ?_,rejected _ ?_,rejected _ ?_,?_,?_,?_⟩
  · simp [Domain,Related,sample,target]
  · simp [Domain,Related,Linked,sample]
  · simp [Domain,sample]
  · simp [Domain,Fresh,CaseAssignment.Unexpressed,participant,sample]
  · rw [← sound_complete,examples.1]
    decide
  · rw [← sound_complete,examples.1]
    decide
  · rw [← sound_complete,examples.2.2.2.1]
    decide

end Panini.Whole.StandingKrt
