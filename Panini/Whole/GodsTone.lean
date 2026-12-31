import Panini.Whole.Attachment
import Panini.Whole.GenitiveJoin
import Panini.Whole.VerseCount
import Panini.Certified.AttestedLimits
import Panini.Certified.AttributeUsage
import Panini.Certified.CaseCompounds
import Panini.Certified.FirstAccent
import Panini.Certified.FurtherPitch
import Panini.Certified.AccentRemainders

/-!
# Which member keeps its pitch after two supports form a compound?

The Kāśikā on 6.2.37 makes the number of the resulting dvandva relevant,
with two flexible pairs and a repeated plural with two contours. Under
38, the same mahat and vrīhi contrast by *formation*. Under 43 compare
yūpa-dāru with kubera-bali. Under 45–48 compare suffix history, meaning
and role. This pass resolves just these proposals against 6.1.223.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
* Formation follows the respective imported readings of 2.1.24, 32, 36,
  57, 61 and 2.2.8–17, 29. See the Kāśikā and the qualifications there.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/

Domain: one ordered analysis, two occurrences, compound branch only.
IAST lexical keys, intended dependencies, senses, histories and lexical
pitches are supplied. SLP1 compositional pieces are supplied separately
(e.g. mahā- for mahat). Vowel counts are checked before junction and
external inflection. No lexical lookup from spelling, member ordering,
sup deletion, dependent pitch, or evidence for a free paraphrase is
inferred. Coordination and praise use nominative supports. Cardinality
counts expressed units (one for a collective, at least two for an
enumeration). Only the enumerated number inventory of 37 is used.
For 42 use closed unjoined IAST member keys whose concatenation gives
the cited lemma, in the genitive and attributive branches only.
No open gaṇa, pārevaḍavā, object go-sāda, deity-specific double retention,
comparison special cases, other accents or general precedence system.
A final contour here records the background, without distinguishing
another independently applicable prescription of the same contour.
-/
namespace Panini.Whole.GodsTone

open Batch Certified
open CompoundPitch (Beat Pitch Member Boundary)
open CompoundScope (Term)
open B132 (nuclei)

structure Part where
  term : Term
  slp : String
  head : Beat
  tail : List Beat

def Part.key (x : Part) := x.term.word.stem
def Part.id (x : Part) := x.term.word.token
def Part.member (x : Part) : Member := ⟨x.key,x.head,x.tail⟩

structure Pair where
  x : Part
  y : Part

def Pair.terms (p : Pair) : CompoundScope.Pair := ⟨p.x.term,p.y.term⟩
def Pair.keys (p : Pair) := (p.x.key,p.y.key)
def Pair.site (p : Pair) : Boundary := {x := p.x.member, y := p.y.member}
def Pair.whole (p : Pair) := p.x.slp ++ p.y.slp

structure Attribute where
  modifier : String
  head : String
  domainM : List Nat
  domainH : List Nat
  attestations : List AttributeUsage.Citation
  first : CompoundPitch.Suffix := .none
  second : CompoundPitch.Suffix := .none
  named : Bool := false

structure Genitive where
  links : List (Nat × Nat)
  formation : CompoundLimits.Formation := .other
  meaning : CompoundLimits.HeadSense := .other
  relation : CompoundLimits.Relation := .other
  use : CompoundLimits.Use := .other

/-- Each interpretation carries its own independent evidence. In the
object reading the participle is analyzed as kta. In the instrumental
reading its suffix is recovered through a possibly nested history. -/
inductive Reading where
  | conjunct (ca : B023.Ca) (units : Nat)
  | possession (g : Genitive)
  | praise (left right : List CaseCompounds.Sense) (history : List CaseCompounds.Affix)
  | attribute (a : Attribute)
  | purpose (link : CompoundScope.Link) (controller : CompoundScope.Gender)
      (suffix : CompoundPitch.Suffix)
  | object (preverbs : List String) (sense : CompoundPitch.LexSense)
  | means (history : AttestedLimits.HeadHistory) (edges : List CaseAssignment.Slot)
      (participle : CompoundPitch.Role)

structure Input where
  p : Pair
  reading : Reading

/-! ## Admission of the actual two occurrences -/

def wordAs (x : Part) (row : Fin 7) (c : B023.Vibhakti) : Coordination.Word :=
  ⟨x.id,x.key,if B018.nominalRow x.term.word = some row then some c else none⟩

def conjunction (p : Pair) (c : B023.Ca) : Coordination.Query Coordination.Coordination :=
  ⟨⟨[wordAs p.x 0 .nom,wordAs p.y 0 .nom],some c⟩,.join .dvandva [p.x.id,p.y.id]⟩

def Nominatives (p : Pair) :=
  B018.nominalRow p.x.term.word = some 0 ∧ B018.nominalRow p.y.term.word = some 0

def Joint (p : Pair) (c : B023.Ca) (k : Nat) :=
  Nominatives p ∧ ((c = .itaretara ∧ 2 ≤ k) ∨ (c = .samahara ∧ k = 1))

def jointly (p : Pair) (c : B023.Ca) (k : Nat) :=
  Coordination.coordinate (conjunction p c) &&
    (if c == .samahara then k == 1 else decide (2 ≤ k))

theorem jointly_iff (p : Pair) (c : B023.Ca) (k : Nat) :
    jointly p c k = true ↔ Joint p c k := by
  have supp (x : Part) : (∃ s, (wordAs x 0 .nom).vibhakti = some s) ↔
      B018.nominalRow x.term.word = some 0 := by
    unfold wordAs
    split <;> simp_all
  have many : Coordination.Many (conjunction p c).input.members ↔ Nominatives p := by
    simp [Coordination.Many,conjunction,Nominatives,supp]
  rw [jointly,Bool.and_eq_true,Coordination.exactCoordination.iff_spec,
    Coordination.coordinateSpec,many]
  cases c <;> simp [Joint,conjunction,Coordination.Choice,wordAs]

def possess (p : Pair) (g : Genitive) : CompoundLimits.Gen :=
  {pair := ⟨wordAs p.x 5 .gen,wordAs p.y 0 .nom,g.links⟩
   dependentRef := p.x.term.referent, headRef := p.y.term.referent
   formation := g.formation, sense := g.meaning, relation := g.relation, use := g.use}

def appraise (x : Part) (s : List CaseCompounds.Sense) (a : List CaseCompounds.Affix) :
    CaseCompounds.Member :=
  {key := x.key, unitId := x.term.unitId, vibhakti := .nom,
   object := x.term.referent, ground := x.term.ground, senses := s, affixes := a}

def commend (p : Pair) (l r : List CaseCompounds.Sense) (h : List CaseCompounds.Affix) :
    CaseCompounds.Query :=
  {left := appraise p.x l [], right := appraise p.y r h, result := .tatpurusa .left .right}

def modify (p : Pair) (a : Attribute) : AttributeUsage.Input :=
  ⟨⟨p.x.term,a.modifier,a.domainM⟩,⟨p.y.term,a.head,a.domainH⟩,a.attestations⟩

def goal (p : Pair) (r : CompoundScope.Link) (g : CompoundScope.Gender) :
    CompoundScope.Purpose :=
  ⟨p.terms,r,g,.compound .tatpurusa p.terms.members,
    if p.y.key = "artha" then some g else none⟩

def actor (p : Pair) (h : AttestedLimits.HeadHistory) (es : List CaseAssignment.Slot) :
    AttestedLimits.Instrumental :=
  ⟨⟨p.terms,.description,.compound .tatpurusa p.terms.members⟩,h,es⟩

def forms (p : Pair) : Reading → Bool
  | .conjunct c k => jointly p c k
  | .possession g => (GenitiveJoin.plans (possess p g)).contains
      (GenitiveJoin.joined (possess p g))
  | .praise l r h => B018.nominalRow p.x.term.word == some 0 &&
      B018.nominalRow p.y.term.word == some 0 &&
      CaseCompounds.run .shared CaseCompounds.praiseFirst (commend p l r h)
  | .attribute a => AttributeUsage.offers
      ⟨modify p a,.joined .tatpurusa [p.x.term.word,p.y.term.word]⟩
  | .purpose r g _ => CompoundScope.purposeRun (goal p r g)
  | .object _ _ => CompoundScope.dependent ⟨p.terms,.compound .tatpurusa p.terms.members⟩
  | .means h es _ => AttestedLimits.instrument (actor p h es)

def Formed (p : Pair) : Reading → Prop
  | .conjunct c k => Joint p c k
  | .possession g =>
    let x := possess p g
    CompoundLimits.Source x ∧ ¬GenitiveJoin.Barred x ∧
      (GenitiveJoin.Forced x ∨ ¬GenitiveJoin.Withheld x)
  | .praise l r h =>
    let x := appraise p.x l []
    let y := appraise p.y r h
    Nominatives p ∧ x.unitId = y.unitId ∧ CaseCompounds.InFrame .shared x y ∧
      CaseCompounds.PraiseFirst {} x y
  | .attribute a =>
    let x := (modify p a).modifier
    let y := (modify p a).head
    AttributeUsage.Linked x y ∧ AttributeUsage.Warrant x.key y.key a.attestations true
  | .purpose r _ _ => CompoundScope.HasCase p.x.term 3 ∧ CompoundScope.Related p.terms ∧
      (p.y.key = "artha" ∨ r = .materialFor ∨ p.y.key = "bali" ∨ p.y.key = "hita" ∨
        p.y.key = "sukha" ∨ p.y.key = "rakṣita")
  | .object _ _ => CompoundScope.HasCase p.x.term 1 ∧
      (p.y.key = "śrita" ∨ p.y.key = "atīta" ∨ p.y.key = "patita" ∨ p.y.key = "gata" ∨
       p.y.key = "atyasta" ∨ p.y.key = "prāpta" ∨ p.y.key = "āpanna") ∧
      CompoundScope.Related p.terms
  | .means h es _ =>
      ((⟨p.y.id,p.x.id,.agent⟩ : CaseAssignment.Slot) ∈ es ∨
       (⟨p.y.id,p.x.id,.instrument⟩ : CaseAssignment.Slot) ∈ es) ∧
      AttestedLimits.Participial h ∧ CompoundScope.HasCase p.x.term 2 ∧
      CompoundScope.Related p.terms

theorem forms_iff (p : Pair) (r : Reading) : forms p r = true ↔ Formed p r := by
  cases r with
  | conjunct c k => exact jointly_iff p c k
  | possession g => exact List.contains_iff_mem.trans (GenitiveJoin.join_iff _)
  | praise l r h =>
    simp only [forms,Formed,Bool.and_eq_true,beq_iff_eq,Nominatives,
      CaseCompounds.exactPraiseFirst.iff_spec]
    apply and_congr_right
    intro _
    simp [CaseCompounds.Licenses,commend,CaseCompounds.Query.get,
      and_assoc, and_left_comm, and_comm]
  | «attribute» a =>
    simp [forms,Formed,AttributeUsage.exactAttribute.iff_spec,
      AttributeUsage.Prescription,modify]
  | purpose r g s =>
    by_cases e : p.y.term.word.stem = "artha" <;>
      simp [forms,Formed,CompoundScope.exactDative.iff_spec,CompoundScope.dativeSpec,
        goal,CompoundScope.Joins,CompoundScope.Pair.members,Pair.terms,Part.key,e,
        and_comm,and_left_comm,and_assoc]
  | object ps s =>
    simp [forms,Formed,CompoundScope.exactAccusative.iff_spec,CompoundScope.accSpec,
      Pair.terms,Part.key]
  | means h es k =>
    simp [forms,Formed,AttestedLimits.exactInstrument.iff_spec,AttestedLimits.instrumentSpec,
      AttestedLimits.Construction,actor,CompoundScope.Pair.members,Pair.terms,Part.id]

/-! ## A common tier for all three pitch interfaces -/

abbrev Tier := List Pitch

def keep (p : Pair) := CompoundPitch.score p.site .lexical
def last (p : Pair) := FurtherPitch.ordinary p.site

def Aligned (p : Pair) :=
  nuclei p.x.slp = p.x.member.all.length ∧ nuclei p.y.slp = p.y.member.all.length

def Domain (i : Input) :=
  i.p.x.id ≠ i.p.y.id ∧ Aligned i.p ∧ Formed i.p i.reading

def lower (t : Pitch) : B132.Tone :=
  match t with
  | .low => .low
  | .high => .udatta
  | .svarita => .svarita

def background (p : Pair) : AccentRemainders.Samasa :=
  ⟨⟨{base := p.whole},(last p).map lower⟩,.elsewhere,p.y.slp,[]⟩

theorem silence_eq (xs : List Beat) :
    CompoundPitch.silence xs = List.replicate xs.length .low := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    change Pitch.low :: CompoundPitch.silence l = _
    rw [ih,List.length_cons,List.replicate_succ]

theorem last_eq (p : Pair) :
    last p = List.replicate (p.x.member.all.length + p.y.tail.length) .low ++ [.high] := by
  unfold last FurtherPitch.ordinary
  rw [silence_eq,List.length_append]
  rfl

-- connects: Panini.Whole.VerseCount | Panini.Certified.AccentRemainders | background_valid | The right edge of the joined SLP1 stems has the same final high as the independent compound-slot implementation.
theorem background_valid (p : Pair) (h : Aligned p) :
    AccentRemainders.compound (background p) = true := by
  have width : nuclei p.whole = p.x.member.all.length + p.y.tail.length + 1 := by
    rw [Pair.whole,Verse.total,h.1,h.2]
    simp [Member.all,Part.member,Nat.add_assoc]
  rw [AccentRemainders.exactCompound.iff_spec]
  refine ⟨.inr rfl,?_,?_⟩
  · change nuclei p.whole ≠ 0
    omega
  · have empty : nuclei "" = 0 := rfl
    simp [AccentBases.Peak,AccentBases.size,background,width,empty,last_eq,
      B132.acute,B132.lows,lower]
    omega

def mark : Pitch → Option B134.Pitch
  | .low => none
  | .high => some .udatta
  | .svarita => some .svarita

def old (p : Pair) := (p.x.member.all.map Beat.lexical).map mark
def Marked (p : Pair) := ∃ t, some t ∈ old p

def noticed (p : Pair) := (old p).any Option.isSome
theorem noticed_iff (p : Pair) : noticed p = true ↔ Marked p := by
  rw [noticed,List.any_eq_true]
  constructor
  · rintro ⟨_|v,h,e⟩
    · contradiction
    exact ⟨v,h⟩
  · rintro ⟨v,h⟩
    exact ⟨some v,h,rfl⟩

def readAt (p : Pair) (t : Tier) : FurtherPitch.Claim :=
  ⟨{b := p.site},t⟩

theorem distinct (p : Pair) : last p ≠ keep p := by
  intro bad
  have eq := congrArg List.reverse bad
  rw [last_eq,keep,CompoundPitch.score,silence_eq,List.reverse_append,List.reverse_append,
    List.reverse_replicate,List.reverse_replicate] at eq
  simp [Pair.site,Part.member,Member.all,List.replicate_succ] at eq

def firstQuery (p : Pair) (form : FirstAccent.Formation := .other)
    (role : FirstAccent.Case := .none) (senses : List FirstAccent.Sense := []) :
    FirstAccent.Query :=
  ⟨{first := p.x.key, second := p.y.key, formation := form, sourceCase := role,
    senses := senses, kind := if role = .none then .apposition else .dependent},
    old p,p.y.member.all.length,(keep p).map mark⟩

theorem event (p : Pair) (f : FirstAccent.Formation) (c : FirstAccent.Case)
    (ss : List FirstAccent.Sense) :
    FirstAccent.Event .retain (firstQuery p f c ss) ↔ Marked p := by
  refine and_iff_left ?_
  refine ⟨(CompoundPitch.silence p.y.member.all).map mark,?_,?_⟩
  · rw [FirstAccent.low_iff,silence_eq,List.map_replicate]
    rfl
  · change (p.x.member.all.map Beat.lexical ++
      CompoundPitch.silence p.y.member.all).map mark = _
    exact List.map_append

/-! ## Compute number from the units to be expressed. Check retention and
the final alternative separately on that very numbered dvandva. -/

def column : B063.Count → FurtherPitch.Number
  | .sg => .sg
  | .du => .du
  | .pl => .pl

def special (p : Pair) (k : Nat) (t : Tier) :=
  (Integration.NumberCase.number? k).any fun n =>
    FurtherPitch.coordinate ⟨readAt p t,true,column n⟩

def Listed (p : Pair) (k : Nat) :=
  ∃ n, Nominal.Numbered k n ∧ FurtherPitch.Numbered (column n) p.keys

-- connects: Panini.Whole.Attachment | Panini.Certified.FurtherPitch | special_iff | The numeric column of the entire compound selects its licensed first and final contours with no independent choice of number.
theorem special_iff (p : Pair) (k : Nat) (t : Tier) :
    special p k t = true ↔ Listed p k ∧
      (t = keep p ∨ (p.keys = FurtherPitch.repeated ∧ t = last p)) := by
  have opt (a : Option B063.Count) (f : B063.Count → Bool) :
      a.any f = true ↔ ∃ n, a = some n ∧ f n = true := by cases a <;> simp
  simp only [special,opt,Nominal.column,FurtherPitch.exactCoordinate.iff_spec,
    FurtherPitch.Coordinate,FurtherPitch.Effect,CompoundPitch.realizes_iff,
    FurtherPitch.ordinary_iff,FurtherPitch.keys,readAt,Pair.site,Part.member,Listed,
    Pair.keys,keep,last,true_and,← and_assoc,exists_and_right]

/-! ## Specific first-member proposals

Use the underlying case of a successful formation, even though that
ending is absent from the pitch tier. Lexical and kta qualifications
can overlap. They support the *same* retained reading and contribute
only one candidate. In the appositional branch the kta test of 46 is
restricted to the modifier analysis supplied under 2.1.57. -/

def honorific (p : Pair) :=
  FirstAccent.run FirstAccent.great .retain (firstQuery p .sanMahat) ||
    FirstAccent.run FirstAccent.allGods .retain (firstQuery p .sanMahat)

def PraiseKey (p : Pair) :=
  (p.x.key = "mahat" ∧
    (p.y.key = "vrīhi" ∨ p.y.key = "aparāhṇa" ∨ p.y.key = "gṛṣṭi" ∨
     p.y.key = "iṣvāsa" ∨ p.y.key = "jābāla" ∨ p.y.key = "bhāra" ∨
     p.y.key = "bhārata" ∨ p.y.key = "hailihila" ∨ p.y.key = "raurava" ∨
     p.y.key = "pravṛddha")) ∨
  (p.y.key = "vaiśvadeva" ∧ (p.x.key = "kṣullaka" ∨ p.x.key = "mahat"))

def genitive (p : Pair) :=
  FirstAccent.run FirstAccent.camel .retain (firstQuery p .other .genitive) ||
    FirstAccent.run FirstAccent.cow .retain (firstQuery p .other .genitive)

def AnimalKey (p : Pair) :=
  (p.x.key = "uṣṭra" ∧ (p.y.key = "sādi" ∨ p.y.key = "vāmi")) ∨
    (p.x.key = "go" ∧ (p.y.key = "sāda" ∨ p.y.key = "sādi" ∨ p.y.key = "sārathi"))

/-- Use the same two lexical identities that licensed the compound.
The entire lemma is reconstructed here, never supplied separately. -/
def traditional (p : Pair) (k : CompoundPitch.Construction) (name : Bool) :=
  FurtherPitch.households {
    whole := p.x.key ++ p.y.key
    claim := ⟨{b := {p.site with form := k,named := name},tatpurusa := true},keep p⟩}

def Printed (p : Pair) (k : CompoundPitch.Construction) (name : Bool) :=
  let w := p.x.key ++ p.y.key
  ((w = "kurugārhapata" ∨ w = "vṛjigārhapata" ∨ w = "taitilakadrū" ∨
     w = "dāsībhāra") ∧ k = .genitive) ∨
  ((w = "riktaguru" ∨ w = "asūtajaratī" ∨ w = "aślīladṛḍharūpā") ∧ k = .karmadharaya) ∨
  (w = "paṇyakambala" ∧ name = true) ∨ w = "devahūti" ∨ w = "devajūti" ∨
    w = "devasūti" ∨ w = "devanīti" ∨ w = "vasunīti" ∨ w = "oṣadhi" ∨ w = "candramas"

theorem traditional_iff (p : Pair) (k : CompoundPitch.Construction) (name : Bool) :
    traditional p k name = true ↔ Printed p k name := by
  simp [traditional,FurtherPitch.exactHouseholds.iff_spec,FurtherPitch.Households,
    FurtherPitch.Effect,CompoundPitch.realizes_iff,Printed,keep,CompoundPitch.score]

def senses : CompoundScope.Link → List FirstAccent.Sense
  | .materialFor => [.materialProduct]
  | _ => []

def beneficiary (p : Pair) (r : CompoundScope.Link) (s : CompoundPitch.Suffix) :=
  let q := firstQuery p .other .dative (senses r)
  FirstAccent.run FirstAccent.material .retain q ||
    FirstAccent.run FirstAccent.purpose .retain q ||
    CompoundPitch.applyPitch .lexical false
      (CompoundPitch.beforeKta (fun b => b.form == .dative))
      ⟨{p.site with form := .dative, secondAffix := s},keep p⟩

def adjective (p : Pair) (a : Attribute) :=
  FirstAccent.run FirstAccent.allGods .retain (firstQuery p) ||
    FirstAccent.run FirstAccent.camel .retain (firstQuery p) ||
    CompoundPitch.applyPitch .lexical false (CompoundPitch.beforeKta CompoundPitch.apposed)
      ⟨{p.site with form := .karmadharaya, firstAffix := a.first, secondAffix := a.second},
        keep p⟩

def claim (p : Pair) : Reading → Bool
  | .conjunct _ k => special p k (keep p)
  | .possession _ => genitive p || traditional p .genitive false
  | .praise .. => honorific p
  | .attribute a => adjective p a || traditional p .karmadharaya a.named
  | .purpose r _ s => beneficiary p r s
  | .object ps m =>
    CompoundPitch.applyPitch .lexical false (CompoundPitch.beforeKta CompoundPitch.unprefixed)
      ⟨{p.site with form := .accusative, secondAffix := .kta, preverbs := ps, sense := m},
        keep p⟩
  | .means h _ role =>
    CompoundPitch.applyPitch .lexical false (CompoundPitch.beforeKta CompoundPitch.instrument)
      ⟨{p.site with
          form := .instrumental, role := role
          secondAffix := if AttestedLimits.traceKta h then .kta else .none},keep p⟩

def Grounds (p : Pair) : Reading → Prop
  | .conjunct _ k => Listed p k
  | .possession _ => AnimalKey p ∨ Printed p .genitive false
  | .praise .. => PraiseKey p
  | .attribute a =>
      (p.y.key = "vaiśvadeva" ∧ p.x.key = "kṣullaka") ∨
      (p.x.key = "uṣṭra" ∧ (p.y.key = "sādi" ∨ p.y.key = "vāmi")) ∨
      (a.second = .kta ∧ a.first ≠ .kta ∧ a.first ≠ .ktavatu) ∨
      Printed p .karmadharaya a.named
  | .purpose r _ s => r = .materialFor ∨ p.y.key = "artha" ∨ s = .kta
  | .object ps m => m ≠ .abandoned ∧ ps = []
  | .means h _ role => AttestedLimits.Participial h ∧ role = .object

def privileged (i : Input) := noticed i.p && claim i.p i.reading
def Privilege (i : Input) := Marked i.p ∧ Grounds i.p i.reading

theorem beneficiary_iff (p : Pair) (r : CompoundScope.Link) (s : CompoundPitch.Suffix)
    (m : Marked p) :
    beneficiary p r s = true ↔ r = .materialFor ∨ p.y.key = "artha" ∨ s = .kta := by
  have eq : FirstAccent.Sense.materialProduct ∈ senses r ↔ r = .materialFor := by
    cases r <;> simp [senses]
  simp only [beneficiary,Bool.or_eq_true,FirstAccent.exactMaterial.iff_spec,
    FirstAccent.exactPurpose.iff_spec,FirstAccent.Material,FirstAccent.Purpose,event,
    CompoundPitch.exactDative.iff_spec,CompoundPitch.Assign,CompoundPitch.InKta,
    CompoundPitch.realizes_iff,m]
  simp [firstQuery,eq,CompoundPitch.score,keep,or_assoc]

theorem claim_iff (p : Pair) (r : Reading) (m : Marked p) :
    claim p r = true ↔ Grounds p r := by
  cases r with
  | conjunct c k => simp [claim,Grounds,special_iff]
  | possession g =>
    simp only [claim,genitive,Bool.or_eq_true,traditional_iff,FirstAccent.exactCamel.iff_spec,
      FirstAccent.exactCow.iff_spec,FirstAccent.Camel,FirstAccent.Cow,event,m]
    simp [Grounds,AnimalKey,firstQuery]
  | praise l r h =>
    simp only [claim,honorific,Bool.or_eq_true,FirstAccent.exactGreat.iff_spec,
      FirstAccent.exactAllGods.iff_spec,FirstAccent.Great,FirstAccent.AllGods,event,m]
    simp [Grounds,PraiseKey,firstQuery]
  | «attribute» a =>
    simp only [claim,adjective,Bool.or_eq_true,traditional_iff,FirstAccent.exactCamel.iff_spec,
      FirstAccent.exactAllGods.iff_spec,FirstAccent.Camel,FirstAccent.AllGods,event,m,
      CompoundPitch.exactApposition.iff_spec,CompoundPitch.Assign,CompoundPitch.InKta,
      CompoundPitch.realizes_iff]
    simp [Grounds,firstQuery,keep,CompoundPitch.score,or_assoc]
  | purpose r g s => exact beneficiary_iff p r s m
  | object ps s =>
    simp [claim,Grounds,CompoundPitch.exactAccusative.iff_spec,CompoundPitch.Assign,
      CompoundPitch.InKta,CompoundPitch.realizes_iff,keep,CompoundPitch.score]
  | means h es r =>
    cases e : AttestedLimits.traceKta h <;>
      simp [claim,Grounds,CompoundPitch.exactInstrument.iff_spec,CompoundPitch.Assign,
        CompoundPitch.InKta,CompoundPitch.realizes_iff,keep,CompoundPitch.score,
        ← AttestedLimits.traceKta_iff,e]

theorem privileged_iff (i : Input) : privileged i = true ↔ Privilege i := by
  rw [privileged,Bool.and_eq_true,noticed_iff,Privilege]
  exact and_congr_right (claim_iff i.p i.reading)

def again (p : Pair) : Reading → Bool
  | .conjunct _ k => special p k (last p)
  | _ => false

def Repeated (p : Pair) : Reading → Prop
  | .conjunct _ k => Listed p k ∧ p.keys = FurtherPitch.repeated
  | _ => False

theorem again_iff (p : Pair) (r : Reading) :
    again p r = true ↔ Repeated p r := by
  cases r <;> simp [again,Repeated,special_iff,distinct]

/-! ## Arbitration and exact output relation -/

inductive Choice where
  | retained | final
  deriving DecidableEq

def admitPair (i : Input) :=
  i.p.x.id != i.p.y.id &&
    nuclei i.p.x.slp == i.p.x.member.all.length &&
    nuclei i.p.y.slp == i.p.y.member.all.length &&
    forms i.p i.reading && AccentRemainders.compound (background i.p)

theorem admission (i : Input) : admitPair i = true ↔ Domain i := by
  simp only [admitPair,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,forms_iff,Domain,Aligned]
  constructor
  · exact fun ⟨⟨⟨⟨d,a⟩,b⟩,f⟩,_⟩ => ⟨d,⟨a,b⟩,f⟩
  · exact fun ⟨d,⟨a,b⟩,f⟩ => ⟨⟨⟨⟨d,a⟩,b⟩,f⟩,background_valid _ ⟨a,b⟩⟩

def run (i : Input) : List (Choice × Tier) :=
  if admitPair i then
    if privileged i then
      (.retained,keep i.p) :: (if again i.p i.reading then [(.final,last i.p)] else [])
    else [(.final,last i.p)]
  else []

/-- The two pitch relations independently check the entire contour,
including every unmarked slot. No generated list occurs in the criterion. -/
def Allows (i : Input) (c : Choice) (t : Tier) :=
  Domain i ∧ match c with
    | .retained => Privilege i ∧ CompoundPitch.Realizes .lexical i.p.site t
    | .final => (¬Privilege i ∨ Repeated i.p i.reading) ∧
        FurtherPitch.Ordinary (readAt i.p t)

-- connects: Panini.Certified.Coordination | Panini.Certified.FurtherPitch | run_iff | After genuine coordination only the licensed cardinal column can retain, and the doubled entry preserves both sites.
-- connects: Panini.Certified.CaseCompounds | Panini.Certified.FirstAccent | run_iff | A praise derivation can preserve mahat where a genitive derivation of the same keys cannot.
-- connects: Panini.Certified.CompoundScope | Panini.Certified.CompoundPitch | run_iff | Dative purpose and accusative selection feed the actual first tier, with kta history, meaning and preverb restrictions.
-- connects: Panini.Whole.GenitiveJoin | Panini.Certified.FurtherPitch | run_iff | Even a printed dāsībhāra-type compound requires the joined genitive plan to survive the competing restrictions.
-- connects: Panini.Certified.AttributeUsage | Panini.Certified.CompoundPitch | run_iff | Under a warranted modifier-first construction the preceding niṣṭhā blocks the kta-based privilege.
-- connects: Panini.Certified.AttestedLimits | Panini.Certified.CompoundPitch | run_iff | The instrumental needs a dependency at these two occurrences and a participial history before its denoted role can displace the final accent.
theorem run_iff (i : Input) (c : Choice) (t : Tier) :
    (c,t) ∈ run i ↔ Allows i c t := by
  have ord : FurtherPitch.Ordinary (readAt i.p t) ↔ t = last i.p :=
    FurtherPitch.ordinary_iff _
  simp only [Allows,← admission,← privileged_iff,← again_iff,ord,CompoundPitch.realizes_iff]
  unfold run
  cases a : admitPair i <;> cases b : privileged i <;> cases d : again i.p i.reading <;>
    cases c <;> simp [keep,CompoundPitch.realizes_iff,ord]

theorem progress (i : Input) : Domain i ↔ ∃ c t, Allows i c t := by
  constructor
  · intro h
    by_cases g : Privilege i
    · exact ⟨.retained,keep i.p,h,g,(CompoundPitch.realizes_iff ..).mpr rfl⟩
    · exact ⟨.final,last i.p,h,.inl g,(FurtherPitch.ordinary_iff _).mpr rfl⟩
  · rintro ⟨c,t,h⟩
    exact h.1

def pass : Pass Input Choice Tier where
  accepts := Domain
  allows := Allows
  run := run
  checked := run_iff
  progress := progress

/-- One formation, one background and at most two tier candidates.
The history traversal is structural, the slot and evidence loops are
finite list operations. There is no recursion on generated candidates. -/
theorem bound (i : Input) : (run i).length ≤ 2 ∧ (run i).Nodup := by
  unfold run
  repeat' split
  all_goals simp

theorem two_distinct (i : Input) :
    (run i).length = 2 ↔ Domain i ∧ Privilege i ∧ Repeated i.p i.reading := by
  rw [← admission,← privileged_iff,← again_iff]
  unfold run
  cases admitPair i <;> cases privileged i <;> cases again i.p i.reading <;> simp

theorem no_fallback (i : Input) (h : Privilege i) (n : ¬Repeated i.p i.reading) :
    last i.p ∉ pass.outputs i := by
  rw [Pass.realizes]
  rintro ⟨c,hc⟩
  change Allows i c (last i.p) at hc
  cases c with
  | retained => exact distinct i.p ((CompoundPitch.realizes_iff ..).mp hc.2.2)
  | final => exact hc.2.1.elim (fun e => e h) n

theorem length_preserved (i : Input) (c : Choice) (t : Tier) (h : (c,t) ∈ run i) :
    t.length = nuclei i.p.whole := by
  have g := (run_iff ..).mp h
  obtain ⟨a,b⟩ := g.1.2.1
  rw [Pair.whole,Verse.total,a,b]
  cases c with
  | retained =>
    rw [(CompoundPitch.realizes_iff ..).mp g.2.2]
    exact CompoundPitch.complete _ _
  | final =>
    have e : t = last i.p := (FurtherPitch.ordinary_iff _).mp g.2.2
    simp [e,last_eq,Member.all,Part.member,Nat.add_assoc]

/-! ## Concrete pairs and controls. Spellings are pre-junction stems.
The two number tests with a changed count are tests of rule scope,
without asserting a new attested lexical citation at that count. -/
private def part (i : Nat) (k s : String) (slot : B018.Sup) (h : Pitch)
    (tail : Tier) (referent : Nat := 0) : Part :=
  ⟨⟨⟨i,k,.sup slot⟩,1,referent,i,false⟩,s,⟨h,.low⟩,tail.map fun t => ⟨t,.low⟩⟩

private def pairOf (x y : Part) (r : Reading) : Input := ⟨⟨x,y⟩,r⟩

private def schools (k : Nat) (c := B023.Ca.itaretara) :=
  pairOf (part 1 "mauda" "mOda" 2 .low [.high] 1)
    (part 2 "paippalāda" "pEppalAda" 2 .low [.low,.low,.high] 2) (.conjunct c k)

example : run (schools 4) =
    [(.retained,[.low,.high,.low,.low,.low,.low]),
     (.final,[.low,.low,.low,.low,.low,.high])] := by decide
example : run (schools 2) = [(.final,[.low,.low,.low,.low,.low,.high])] ∧
    run (schools 4 .anvacaya) = [] ∧ run (schools 1) = [] := by decide

private def students (k : Nat) :=
  pairOf (part 1 "kārta" "kArta" 0 .low [.high] 1)
    (part 2 "kaujapa" "kOjapa" 0 .low [.low,.high] 2) (.conjunct .itaretara k)

example : run (students 2) = [(.retained,[.low,.high,.low,.low,.low])] ∧
    run (students 3) = [(.final,[.low,.low,.low,.low,.high])] := by decide

private def great (right : Part) (sense : Nat) :=
  pairOf (part 1 "mahat" "mahA" 0 .low [.high]) right (.praise [.praise sense] [] [])

private def rice := part 2 "vrīhi" "vrIhi" 0 .high [.low]
private def gods := part 2 "vaiśvadeva" "vESvadeva" 0 .low [.low,.low,.high]

example : run (great rice 2) = [(.retained,[.low,.high,.low,.low])] ∧
    run (great rice 1) = [] ∧
    run (pairOf (part 1 "mahat" "mahat" 15 .low [.high] 1) rice
      (.possession {links := [(1,2)]})) = [(.final,[.low,.low,.low,.high])] := by decide

example : run (great gods 2) = [(.retained,[.low,.high,.low,.low,.low,.low])] := by decide

private def loadOf (g : Genitive) :=
  pairOf (part 1 "dāsī" "dAsI" 15 .low [.high] 1) (part 2 "bhāra" "BAra" 0 .low [.high] 2)
    (.possession g)

example : run (loadOf {links := [(2,1)]}) = [(.retained,[.low,.high,.low,.low])] ∧
    run (loadOf {links := [(2,3)]}) = [] ∧
    run (loadOf {links := [(2,1)],relation := .group .quality}) = [] := by decide

example : run (pairOf (part 1 "go" "go" 15 .high [] 1)
    (part 2 "sādi" "sAdi" 0 .low [.high] 2) (.possession {links := [(2,1)]})) =
      [(.retained,[.high,.low,.low])] ∧
    run (pairOf (part 1 "uṣṭra" "uzwra" 15 .high [.low] 1)
      (part 2 "vāmi" "vAmi" 0 .low [.high] 2) (.possession {links := [(2,1)]})) =
      [(.retained,[.high,.low,.low,.low])] := by decide

private def little (citations : List AttributeUsage.Citation) :=
  pairOf (part 1 "kṣullaka" "kzullaka" 0 .low [.low,.high]) gods
    (.attribute {
      modifier := "small",head := "rite",domainM := [0,1],domainH := [0,2]
      attestations := citations})

example : run (little [[[("kṣullaka","small"),("vaiśvadeva","rite")]]]) =
      [(.retained,[.low,.low,.high,.low,.low,.low,.low])] ∧
    run (little []) = [] := by decide

private def wood (link : CompoundScope.Link) :=
  pairOf (part 1 "yūpa" "yUpa" 9 .high [.low]) (part 2 "dāru" "dAru" 0 .high [.low])
    (.purpose link .neuter .none)

example : run (wood .materialFor) = [(.retained,[.high,.low,.low,.low])] ∧
    run (wood .implementFor) = [] ∧
    run (pairOf (part 1 "kubera" "kubera" 9 .low [.low,.high])
      (part 2 "bali" "bali" 0 .low [.high]) (.purpose .other .masculine .none)) =
      [(.final,[.low,.low,.low,.low,.high])] := by decide

private def benefit (slot : B018.Sup) :=
  pairOf (part 1 "manuṣya" "manuzya" slot .low [.low,.svarita])
    (part 2 "hita" "hita" 0 .low [.high]) (.purpose .other .neuter .kta)

example : run (benefit 9) = [(.retained,[.low,.low,.svarita,.low,.low])] ∧
    run (benefit 6) = [] := by decide

example : run (pairOf (part 1 "mātṛ" "mAtf" 9 .low [.high])
    (part 2 "artha" "arTa" 0 .high [.low]) (.purpose .other .neuter .none)) =
      [(.retained,[.low,.high,.low,.low])] := by decide

example : run (pairOf (part 1 "grāma" "grAma" 3 .high [.low])
    (part 2 "gata" "gata" 0 .low [.high]) (.object [] .other)) =
      [(.retained,[.high,.low,.low,.low])] ∧
    run (pairOf (part 1 "sukha" "suKa" 3 .high [.low])
      (part 2 "prāpta" "prApta" 0 .low [.high]) (.object ["pra"] .other)) =
      [(.final,[.low,.low,.low,.high])] := by decide

private def bite (actorId : Nat) :=
  pairOf (part 1 "ahi" "ahi" 6 .low [.high]) (part 2 "hata" "hata" 0 .low [.high])
    (.means (.base .kta) [⟨2,actorId,.agent⟩] .object)

example : run (bite 1) = [(.retained,[.low,.high,.low,.low])] ∧
    run (bite 3) = [] ∧
    run (pairOf (part 1 "ratha" "raTa" 6 .high [.low])
      (part 2 "yāta" "yAta" 0 .low [.high])
      (.means (.base .kta) [⟨2,1,.instrument⟩] .agent)) =
        [(.final,[.low,.low,.low,.high])] := by decide

end Panini.Whole.GodsTone
