import Panini.Whole.Belonging
import Panini.Whole.GodsTone
import Panini.Whole.Nominal
import Panini.Whole.SchoolStudy
import Panini.Certified.RegionalSense

/-!
# Pūrva and apara before a school, a text, or an account

Kāśikā and Nyāsa on 6.2.104 explicitly compare pūrvapāṇinīyāḥ with
pūrvapāṇinīyaṃ śāstram and pūrvaśiṣyāḥ. We take the direct genitive
analysis of the pupils in the Nyāsa, including Kāśakṛtsna, and the
instrumental prokta analysis of the text. See also the two routes
to identifying pupils in the Kāśikā on 6.2.36. This is a single
qualified head, without the coordinated groups or the derivation
through reading a text. It is outside DirectionTone's bahuvrīhis.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.104.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.36.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.120.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.101.htm

A different text can trigger the same pitch as the pupils. The Nyāsa
on 6.2.103 includes time uses. Its literary analysis and the Kāśikā's
pūrvayāyātam and aparayāyātam go with yayātim adhikṛtya in the Nyāsa
on 4.3.87. Only the fixed narrative title in that reading is used.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.103.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.87.htm

The Nyāsa on 103 and 104 names pūrvāpara... as the compound source.
This is 2.1.58 in the project's Kāśikā numbering. The page heading
and Nyāsa have 2.1.57. We take the compound branch. Both special
prescriptions move the high off the compound-final vowel of 6.1.223.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.57.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.223.htm

The finite lexicon supplies realized stem allomorphs after the inner
derivation. We check the semantic licensing and occurrence links, not
the internal choice between cha and aṇ, their spelling, or their pitch.
The generic student noun is śiṣya. Assume neutral non-disparaging use,
the supplied directional reading, ordinary internal suP loss, no other
accent prescription or intervening sound change. The vowel tier is
primary stem pitch before recitation. The nominative at pause is
computed independently on that stem. Scope is masculine plural pupils
and neuter singular works. No inference of lexical provenance from a
bare spelling. In particular, no 7.3.10 grade is inferred from ā.
-/

namespace Panini.Whole.DirectionName

open Batch Certified
open CompoundScope (Term Pair)
open CompoundPitch (Pitch)

/-- The same relation and its arguments will be tested for case and
meaning before the resulting head is allowed to enter a compound. -/
inductive Relation where
  | associated | promulgated | about | authored
  deriving DecidableEq

structure Link where
  source : String
  fromId : Nat := 1
  toId : Nat := 2
  order : List Nat := [1,2]
  edges : List (Nat × Nat) := [(1,2)]
  role : OriginSense.Vibhakti
  relation : Relation
  target : Materials.Referent
  intended : Nat := 1
  expressed : List Nat := [1]
  prior : List RegionalDerivation.Entry := []

def relationCase : OriginSense.Vibhakti → Materials.Case
  | .nom => .nom
  | .acc => .acc
  | .ins => .ins
  | .dat => .dat
  | .abl => .abl
  | .gen => .gen
  | .loc => .loc

def affiliation (a : Link) : Belonging.Input :=
  {f := {stem := a.source, source := a.fromId, head := a.toId,
         order := a.order, links := a.edges, role := relationCase a.role,
         sense := if a.relation == .associated then .belonging else .other,
         target := a.target},
   intended := a.intended, expressed := a.expressed, index := a.prior}

def title (a : Link) : RegionalSense.Site :=
  {stem := a.source, source := a.fromId, head := a.toId, order := a.order,
   links := a.edges, role := a.role,
   target := if a.target == .text then .book else .other,
   sense := match a.relation with
     | .promulgated => .expounded
     | .about => .madeOn
     | .authored => .authored
     | .associated => .other}

def teacher (a : Link) := ["pāṇini","kāśakṛtsna"].contains a.source

def school (a : Link) :=
  teacher a && a.target == .disciple && Belonging.opens (affiliation a)

def treatise (a : Link) :=
  teacher a && a.target == .text && RegionalSense.expounded (title a)

def tale (a : Link) :=
  a.source == "yayāti" && RegionalSense.composed (title a)

/-- Independent requirements on the original arguments. -/
def Related (a : Link) :=
  (∃ rest, a.order = a.fromId :: rest ∧ a.toId ∈ rest) ∧
    a.fromId ≠ a.toId ∧ (a.fromId,a.toId) ∈ a.edges

def Teacher (a : Link) := a.source = "pāṇini" ∨ a.source = "kāśakṛtsna"

def School (a : Link) :=
  Teacher a ∧ a.target = .disciple ∧ Related a ∧ a.role = .gen ∧
  a.relation = .associated ∧ a.intended ∈ a.expressed ∧
  RegionalDerivation.Fresh a.intended a.prior

def Treatise (a : Link) :=
  Teacher a ∧ a.target = .text ∧ Related a ∧ a.role = .ins ∧ a.relation = .promulgated

def Tale (a : Link) :=
  a.source = "yayāti" ∧ a.target = .text ∧ Related a ∧ a.role = .acc ∧ a.relation = .about

theorem teacher_iff (a : Link) : teacher a = true ↔ Teacher a := by
  simp [teacher,Teacher]

theorem school_iff (a : Link) : school a = true ↔ School a := by
  have gen : relationCase a.role = .gen ↔ a.role = .gen := by
    cases a.role <;> decide
  have aff : Belonging.Scope (affiliation a) ↔ Belonging.Association (affiliation a) := by
    have noChange : ¬ Belonging.Change (affiliation a) := by
      intro h
      have e := h.1
      simp [Materials.Product,affiliation] at e
      split at e <;> simp_all
    simp only [Belonging.Scope,noChange,or_false]
    simp [Belonging.Anchored,Belonging.CorporateLine,Belonging.Input.group,affiliation]
  rw [school,Bool.and_eq_true,Bool.and_eq_true,teacher_iff,beq_iff_eq,
    Belonging.opens_iff,aff]
  simp [School,Belonging.Association,Materials.Related,Materials.Support,affiliation,
    Related,gen,ne_comm (a := a.toId),and_assoc,and_left_comm,and_comm]

theorem treatise_iff (a : Link) : treatise a = true ↔ Treatise a := by
  rw [treatise,Bool.and_eq_true,Bool.and_eq_true,teacher_iff,beq_iff_eq,
    RegionalSense.exactExpounded.iff_spec]
  cases r : a.relation <;>
    simp [RegionalSense.Expounded,RegionalSense.InSense,OriginSense.Supported,
      RegionalSense.frame,title,r,Treatise,Related,and_assoc]

theorem tale_iff (a : Link) : tale a = true ↔ Tale a := by
  rw [tale,Bool.and_eq_true,beq_iff_eq,RegionalSense.exactTheme.iff_spec]
  cases r : a.relation <;>
    simp [RegionalSense.Composed,RegionalSense.InSense,OriginSense.Supported,
      RegionalSense.frame,title,r,Tale,Related,and_assoc,and_left_comm,and_comm]

inductive Origin where
  | generic (token : Nat)
  | derivative (link : Link)

def Origin.token : Origin → Nat
  | .generic n => n
  | .derivative a => a.toId

/-- Only the admitted inner histories have a lexical interpretation.
The two senses of pāṇinīya share precisely the same letters. -/
def Origin.slp : Origin → String
  | .generic _ => "Sizya"
  | .derivative a =>
    if a.source = "pāṇini" then "pARinIya"
    else if a.source = "yayāti" then "yAyAta" else "kASakftsna"

def opened : Origin → Bool
  | .generic _ => true
  | .derivative a => school a || treatise a || tale a

def Backed : Origin → Prop
  | .generic _ => True
  | .derivative a => School a ∨ Treatise a ∨ Tale a

theorem opened_iff (o : Origin) : opened o = true ↔ Backed o := by
  cases o <;> simp [opened,Backed,school_iff,treatise_iff,tale_iff,or_assoc]

/-- The generic term denotes a pupil without picking out any teacher.
The work promulgated by the teacher has the reverse combination. -/
def denotes : Origin → CompoundPitch.Denotes
  | .generic _ => .student
  | .derivative a => if school a then .student else if tale a then .narrative else .other

def taught : Origin → Bool
  | .generic _ => false
  | .derivative a => teacher a

def Pupil : Origin → Prop
  | .generic _ => True
  | .derivative a => School a

def Distinctive : Origin → Prop
  | .generic _ => False
  | .derivative a => School a ∨ Tale a

theorem pupil_iff (o : Origin) : denotes o = .student ↔ Pupil o := by
  cases o with
  | generic => simp [denotes,Pupil]
  | derivative a =>
    by_cases h : School a <;> cases e : tale a <;> simp [denotes,Pupil,school_iff,h,e]

structure Input where
  raw : Pair
  origin : Origin
  use : FurtherPitch.DirectionUse
  count : Nat

/-- The output occurrence of the inner relation fixes the qualified
word even when it is the first term in the incoming phrase. -/
def reverseOrder (i : Input) := i.raw.x.word.token == i.origin.token

def ordered (i : Input) : Pair :=
  if reverseOrder i then ⟨i.raw.y,i.raw.x⟩ else i.raw

def joinQuery (i : Input) : CompoundScope.Attribute :=
  ⟨i.raw,if reverseOrder i then .backward else .forward,
    .compound .tatpurusa (ordered i).members,.bare⟩

def Joined (i : Input) :=
  let p := ordered i
  CompoundScope.listed p.x.word.stem ∧ p.x.referent = p.y.referent ∧
    p.x.ground ≠ p.y.ground ∧ CompoundScope.Related p

theorem join_iff (i : Input) :
    CompoundScope.placeFirst (joinQuery i) = true ↔ Joined i := by
  rw [CompoundScope.exactPrior.iff_spec]
  cases e : reverseOrder i <;>
    simp [CompoundScope.precedence,CompoundScope.priorSpec,joinQuery,ordered,e,
      Pair.members,Joined,eq_comm (a := i.raw.x.referent)]

def first (i : Input) :=
  if (ordered i).x.word.stem = "pūrva" then "pUrva" else "apara"

def isPupil (i : Input) := denotes i.origin == .student

def nominative (i : Input) : B018.Affix := .sup (if isPupil i then 2 else 0)

def matching (i : Input) :=
  let p := ordered i
  p.y.word.token == i.origin.token &&
    p.x.word.stem == SchoolStudy.citation (first i) &&
    p.y.word.stem == SchoolStudy.citation i.origin.slp &&
    i.use != .other &&
    !p.x.indeclinable && !p.y.indeclinable &&
    p.x.word.ending == nominative i && p.y.word.ending == nominative i &&
    Nominal.acceptsNumber .nom i.count (if isPupil i then .pl else .sg)

def Matching (i : Input) :=
  let p := ordered i
  p.y.word.token = i.origin.token ∧
    (p.x.word.stem = "pūrva" ∨ p.x.word.stem = "apara") ∧
    p.y.word.stem = SchoolStudy.citation i.origin.slp ∧
    (i.use = .spatial ∨ i.use = .temporal) ∧
    p.x.indeclinable = false ∧ p.y.indeclinable = false ∧
    ((Pupil i.origin ∧ p.x.word.ending = .sup 2 ∧ p.y.word.ending = .sup 2 ∧ 3 ≤ i.count) ∨
     (¬Pupil i.origin ∧ p.x.word.ending = .sup 0 ∧ p.y.word.ending = .sup 0 ∧ i.count = 1))

theorem isPupil_iff (i : Input) : isPupil i = true ↔ Pupil i.origin := by
  rw [isPupil,beq_iff_eq,pupil_iff]

theorem matching_iff (i : Input) : matching i = true ↔ Matching i := by
  have left : (ordered i).x.word.stem = SchoolStudy.citation (first i) ↔
      (ordered i).x.word.stem = "pūrva" ∨ (ordered i).x.word.stem = "apara" := by
    have u : SchoolStudy.citation "pUrva" = "pūrva" := rfl
    have v : SchoolStudy.citation "apara" = "apara" := rfl
    by_cases e : (ordered i).x.word.stem = "pūrva" <;> simp [first,e,u,v]
  have axis : i.use ≠ .other ↔ i.use = .spatial ∨ i.use = .temporal := by
    cases i.use <;> decide
  by_cases h : Pupil i.origin <;>
    simp [matching,Matching,nominative,Nominal.number_iff,Nominal.Numbered,
      left,axis,isPupil_iff,h,and_assoc]

/-! Each constituent is scanned in SLP1. The accent operations in this
window overwrite every lexical pitch, so no lexical marks are needed. -/

def part (x : Term) (s : String) : GodsTone.Part :=
  ⟨x,s,⟨.low,.low⟩,List.replicate (B132.nuclei s - 1) ⟨.low,.low⟩⟩

def pair (i : Input) : GodsTone.Pair :=
  ⟨part (ordered i).x (first i),part (ordered i).y i.origin.slp⟩

theorem positive (i : Input) : 0 < B132.nuclei (first i) ∧ 0 < B132.nuclei i.origin.slp := by
  constructor
  · unfold first
    split <;> decide
  · cases i.origin with
    | generic => simp only [Origin.slp]; decide
    | derivative a =>
      simp only [Origin.slp]
      split
      · decide
      · split <;> decide

theorem aligned (i : Input) : GodsTone.Aligned (pair i) := by
  obtain ⟨l,r⟩ := positive i
  simp [GodsTone.Aligned,pair,part,GodsTone.Part.member,CompoundPitch.Member.all]
  omega

def Domain (i : Input) := Backed i.origin ∧ Matching i ∧ Joined i

def admit (i : Input) :=
  opened i.origin && matching i && CompoundScope.placeFirst (joinQuery i) &&
    AccentRemainders.compound (GodsTone.background (pair i))

theorem admission (i : Input) : admit i = true ↔ Domain i := by
  simp [admit,Domain,opened_iff,matching_iff,join_iff,
    GodsTone.background_valid _ (aligned i),and_assoc]

def info (i : Input) : FurtherPitch.Info :=
  {b := {(pair i).site with form := .karmadharaya, secondSense := denotes i.origin},
   direction := i.use, teacherSubordinate := taught i.origin, tatpurusa := true}

def moved (i : Input) := CompoundPitch.score (info i).b .final

def overrideTone (i : Input) :=
  let q : FurtherPitch.Claim := ⟨info i,moved i⟩
  FurtherPitch.propose FurtherPitch.directionHead .final q ||
    FurtherPitch.propose FurtherPitch.schools .final q

theorem neverCanarata (i : Input) (d : Domain i) :
    (info i).b.y.key ≠ "cānarāṭa" := by
  change (ordered i).y.word.stem ≠ "cānarāṭa"
  rw [d.2.1.2.2.1]
  cases i.origin with
  | generic => simp only [Origin.slp]; decide
  | derivative a =>
    simp only [Origin.slp]
    split
    · decide
    · split <;> decide

/-- The teacher restriction and student denotation are tested separately.
An author or title alone cannot cause the move. -/
theorem criteria (o : Origin) :
    (denotes o = .village ∨ denotes o = .territory ∨ denotes o = .narrative) ∨
      (denotes o = .student ∧ taught o = true) ↔ Distinctive o := by
  cases o with
  | generic => simp [denotes,taught,Distinctive]
  | derivative a =>
    by_cases h : School a
    · simp [denotes,school_iff,h,taught,teacher_iff,h.1,Distinctive]
    · by_cases k : Tale a <;> simp [denotes,school_iff,h,tale_iff,k,Distinctive]

-- connects: Panini.Whole.Belonging | Panini.Certified.FurtherPitch | override_iff | The supported genitive pupil interpretation supplies both requirements of the school accent even when the corresponding text has identical letters.
-- connects: Panini.Certified.RegionalSense | Panini.Certified.FurtherPitch | override_iff | Contrast a literary topic with a text named for its teacher across the same two directional accents.
theorem override_iff (i : Input) (d : Domain i) :
    overrideTone i = true ↔ Distinctive i.origin := by
  have dir : FurtherPitch.Directional (info i) := d.2.1.2.2.2.1
  simp only [overrideTone,Bool.or_eq_true,FurtherPitch.exactDirectionHead.iff_spec,
    FurtherPitch.exactSchools.iff_spec,FurtherPitch.DirectionHead,FurtherPitch.Schools,
    dir,true_and,FurtherPitch.Effect,CompoundPitch.realizes_iff,moved,and_true,
    neverCanarata i d,or_false]
  exact criteria i.origin

inductive Site where
  | modifier | head
  deriving DecidableEq

def choose (i : Input) : Site × GodsTone.Tier :=
  if overrideTone i then (.modifier,moved i) else (.head,GodsTone.last (pair i))

def PitchAt (i : Input) : Site → GodsTone.Tier → Prop
  | .modifier,t => Distinctive i.origin ∧ CompoundPitch.Realizes .final (info i).b t
  | .head,t => ¬Distinctive i.origin ∧ FurtherPitch.Ordinary (GodsTone.readAt (pair i) t)

theorem pitch_iff (i : Input) (d : Domain i) (s : Site) (t : GodsTone.Tier) :
    (s,t) = choose i ↔ PitchAt i s t := by
  by_cases h : Distinctive i.origin <;> cases s <;>
    simp [choose,override_iff i d,h,PitchAt,CompoundPitch.realizes_iff,
      FurtherPitch.ordinary_iff,GodsTone.last,GodsTone.readAt,moved]

def request (i : Input) : Nominal.Request :=
  ⟨(ordered i).x.word.stem ++ (ordered i).y.word.stem,
    if isPupil i then .masc else .neuter,.nom,i.count⟩

abbrev Result := String × GodsTone.Tier

def run (i : Input) : List (Site × Result) :=
  if admit i then
    ((Nominal.grammar false).outputs (request i)).map
      fun w => ((choose i).1,w,(choose i).2)
  else []

def License (i : Input) (s : Site) (o : Result) :=
  Domain i ∧ PitchAt i s o.2 ∧ ∃ h, Nominal.Licenses (request i) h o.1

-- connects: Panini.Certified.CompoundScope | Panini.Certified.FurtherPitch | complete | Only the modifier-first branch on the very qualified occurrence enters the two special final-vowel tests.
-- connects: Panini.Whole.GodsTone | Panini.Whole.Nominal | complete | Realize the ordered pair whose full vowel count supplies the default accent as one nominative at pause.
theorem complete (i : Input) (s : Site) (o : Result) :
    (s,o) ∈ run i ↔ License i s o := by
  rcases o with ⟨w,t⟩
  by_cases d : Domain i
  · simp only [run,if_pos ((admission i).mpr d),License,d,true_and,← pitch_iff i d,
      ← Nominal.words false,List.mem_map]
    constructor
    · rintro ⟨_,m,e⟩
      cases e
      exact ⟨rfl,m⟩
    · rintro ⟨e,m⟩
      exact ⟨w,m,by rw [← e]⟩
  · simp [run,admission,d,License]

theorem ready (i : Input) (d : Domain i) : Nominal.Domain (request i) := by
  constructor
  · change ∃ b, Nominal.BaseOf ((ordered i).x.word.stem ++ (ordered i).y.word.stem) b
    rw [d.2.1.2.2.1]
    have spell (o : Origin) : o.slp ∈ ["pARinIya","kASakftsna","yAyAta","Sizya"] := by
      cases o with
      | generic => simp only [Origin.slp]; decide
      | derivative a =>
        simp only [Origin.slp]
        split
        · decide
        · split <;> decide
    have someBase (s : String) (h : s ∈ ["pARinIya","kASakftsna","yAyAta","Sizya"]) :
        ∀ x : String, x = "pūrva" ∨ x = "apara" →
        ∃ b, Nominal.BaseOf (x ++ SchoolStudy.citation s) b := by
      simp at h
      rcases h with rfl | rfl | rfl | rfl <;> intro x hx <;> rcases hx with rfl | rfl
      all_goals
        simp only [← Nominal.parse_iff]
        exact Option.isSome_iff_exists.mp (by decide)
    exact someBase _ (spell i.origin) _ d.2.1.2.1
  · change 0 < i.count
    rcases d.2.1.2.2.2.2.2.2 with ⟨_,_,_,n⟩ | ⟨_,_,_,n⟩ <;> omega

theorem progress (i : Input) : Domain i ↔ ∃ s o, License i s o := by
  constructor
  · intro d
    have h : Nominal.Domain (request i) := ready i d
    obtain ⟨path,w,m⟩ := ((Nominal.grammar false).progress (request i)).mp h
    exact ⟨(choose i).1,(w,(choose i).2),d,(pitch_iff i d _ _).mp rfl,path,m⟩
  · rintro ⟨_,_,d,_,_⟩
    exact d

def grammar : Pass Input Site Result := ⟨Domain,License,run,complete,progress⟩

/-- One semantic check, a single order choice, two pitch probes, then
a non-ablative nominal cell. Auxiliary scans recurse on finite lists. -/
theorem bound (i : Input) : (run i).length = if admit i then 1 else 0 := by
  unfold run
  split
  · next h =>
      have d := (admission i).mp h
      obtain ⟨⟨b,hb⟩,_⟩ := ready i d
      have num : ∃ c, Nominal.Numbered (request i).count c := by
        rcases d.2.1.2.2.2.2.2.2 with ⟨_,_,_,n⟩ | ⟨_,_,_,n⟩
        · exact ⟨.pl,n⟩
        · exact ⟨.sg,n⟩
      obtain ⟨c,hc⟩ := num
      rw [List.length_map,Pass.outputs,List.length_map,
        Nominal.multiplicity false (request i) b c hb hc]
      simp [request]
  · rfl

/-- A high immediately before the second member is visible in the
contour even after the decision trace is discarded. -/
theorem onset_iff (i : Input) (d : Domain i) :
    (choose i).2[B132.nuclei (first i) - 1]? = some .high ↔ Distinctive i.origin := by
  have tail : (pair i).x.tail.length = B132.nuclei (first i) - 1 := by
    simp [pair,part]
  have len : (pair i).x.member.all.length = B132.nuclei (first i) := (aligned i).1.symm
  by_cases h : Distinctive i.origin
  · simp [choose,override_iff i d,h,moved,CompoundPitch.score,info,GodsTone.Pair.site,
      GodsTone.Part.member,GodsTone.silence_eq,tail,List.getElem?_append_right]
  · have lt : B132.nuclei (first i) - 1 <
        (pair i).x.member.all.length + (pair i).y.tail.length := by
      have p := (positive i).1
      omega
    have l : B132.nuclei (first i) - 1 <
        (List.replicate ((pair i).x.member.all.length + (pair i).y.tail.length) Pitch.low).length :=
      by simpa using lt
    simp [choose,override_iff i d,h,GodsTone.last_eq,List.getElem?_append_left l,
      List.getElem?_replicate,lt]

-- connects: Panini.Certified.FurtherPitch | Panini.Whole.Nominal | visible_iff | After erasing the trace, the first member's last high recovers either the direct school association or the literary theme.
theorem visible_iff (i : Input) :
    (∃ o ∈ grammar.outputs i, o.2[B132.nuclei (first i) - 1]? = some .high) ↔
    Domain i ∧ Distinctive i.origin := by
  constructor
  · rintro ⟨o,m,k⟩
    obtain ⟨s,h⟩ := (grammar.realizes i o).mp m
    have d := h.1
    have eq := (pitch_iff i d s o.2).mpr h.2.1
    exact ⟨d,(onset_iff i d).mp (by rw [← eq]; exact k)⟩
  · rintro ⟨d,h⟩
    obtain ⟨s,o,lic⟩ := (progress i).mp d
    have eq := (pitch_iff i d s o.2).mpr lic.2.1
    exact ⟨o,(grammar.realizes i o).mpr ⟨s,lic⟩,by
      have k := (onset_iff i d).mpr h
      rw [← eq] at k
      exact k⟩

private def student : Link :=
  {source := "pāṇini",role := .gen,relation := .associated,target := .disciple}

private def book : Link :=
  {student with role := .ins,relation := .promulgated,target := .text}

private def narrative : Link :=
  {book with source := "yayāti",role := .acc,relation := .about}

private def word (id : Nat) (key : String) (slot : B018.Sup) : Term :=
  ⟨⟨id,key,.sup slot⟩,7,8,id,false⟩

private def pupils : Input :=
  ⟨⟨word 2 "pāṇinīya" 2,word 3 "pūrva" 2⟩,.derivative student,.spatial,4⟩

private def text : Input :=
  ⟨⟨word 3 "pūrva" 0,word 2 "pāṇinīya" 0⟩,.derivative book,.temporal,1⟩

private def unnamed : Input :=
  {pupils with raw := ⟨word 3 "pūrva" 2,word 2 "śiṣya" 2⟩,origin := .generic 2}

private def otherSchool : Input :=
  {pupils with
    raw := ⟨word 3 "apara" 2,word 2 "kāśakṛtsna" 2⟩,
    origin := .derivative {student with source := "kāśakṛtsna"}}

private def account : Input :=
  {text with raw := ⟨word 3 "pūrva" 0,word 2 "yāyāta" 0⟩,origin := .derivative narrative}

/-- Nominatives given at pause. The Kāśikā's śāstram follows
pūrvapāṇinīyam in continuous speech. Only primary pitch is recorded. -/
theorem contrast :
    run pupils = [(.modifier,"pūrvapāṇinīyāḥ",[.low,.high,.low,.low,.low,.low])] ∧
    run text = [(.head,"pūrvapāṇinīyam",[.low,.low,.low,.low,.low,.high])] ∧
    run unnamed = [(.head,"pūrvaśiṣyāḥ",[.low,.low,.low,.high])] ∧
    run otherSchool = [(.modifier,"aparakāśakṛtsnāḥ",[.low,.low,.high,.low,.low,.low,.low])] ∧
    run account = [(.modifier,"pūrvayāyātam",[.low,.high,.low,.low,.low])] := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem controls :
    run {pupils with origin := .derivative {student with role := .ins}} = [] ∧
    run {pupils with origin := .derivative {student with expressed := []}} = [] ∧
    run {pupils with origin := .derivative {student with edges := [(2,1)]}} = [] ∧
    run {pupils with raw := ⟨word 4 "pāṇinīya" 2,word 3 "pūrva" 2⟩} = [] ∧
    run {pupils with raw := ⟨word 2 "pāṇinīya" 2,{word 3 "pūrva" 2 with referent := 11}⟩} = [] ∧
    run {pupils with count := 2} = [] ∧
    run {text with origin := .derivative {book with relation := .authored}} = [] ∧
    run {account with use := .other} = [] ∧
    run {account with origin := .derivative {narrative with role := .ins}} = [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end Panini.Whole.DirectionName
