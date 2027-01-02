import Panini.Certified.PrefixMeanings
import Panini.Whole.VrddhiStem

/-!
# Nominal extensions, semantic alternatives and the first vowel

The non-counting prescriptions of Certified.PrefixMeanings at 5.4.6–13,
16, 23–24, 26–28, 30–33, 35–37 and 39. Despite the module name these
are taddhita operations. The ṇac and inuṇ continuations have their own
derivation in Whole.EventGrants. The outer tarap and tamap comparison
constructions here take their features from before the degree suffix.
Otherwise the entry and origin describe the whole current nominal.

Test one proposed denotation against every applicable prescription.
Preserve the option of an unextended expression only where offered.
Two grounds for the same edit contribute it once, including temporary
colour due to dyeing or the retained long Vedic alternative. These are
local alternatives before competition with other rules. No assumption
that arbitrary combinations of lexical and semantic facts are attested.

The analyst supplies the lexical entry, the current SLP1 base, morphology,
case of the source, senses, IDs and contextual evidence. A colour history
is a possible loss time and the last time its bearer still exists, in
the same units. Dyeing is independent. A record of speech carries the
time of utterance. Compliance edges already mean action after hearing.
Derive reported content from earlier speech, with the same message used
again when testing an act carried out on hearing it.

Output records a marked edit, the first-vowel grade proposal on the
entire base, and the suffix body after 7.1.2. The marker-free residues
and effective grade markers are lexical data. Keep even a grade which
does not change the vowel. This stops before special placement or
prohibition, the later ṭha substitution, base-final deletion, junction,
gender realization, accent and inflection. A plain option leaves the
input expression available without these new operations.

Readings and examples follow the local Kāśikā notes in
Certified.PrefixMeanings, Certified.EndingChanges and
Certified.VerbAlternation, with Nyāsa on 5.4.32 and 36.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.32.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.36.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
-/

namespace Panini.Whole.PreverbReadings
open Certified PrefixMeanings
open VerbAlternation (Text Mark)
open VrddhiStem (Focus seek Fits probe seek_iff)

structure Utterance where
  id : Nat
  speaker : Nat
  message : Nat
  time : Nat

structure Duration where
  colour : Nat
  loss : Nat
  bearerEnd : Nat

structure Input where
  stem : Text
  word : Entry := .other
  sense : Meaning := .other
  origin : Origin := .other
  feminine : Bool := false
  source : Nat
  target : Nat
  role : CaseRole := .other
  facts : List Fact := []
  utterances : List Utterance := []
  implements : List (Nat × Nat) := []
  histories : List Duration := []
  dyes : List Nat := []
  ending : DegreeEnd := .other
  features : List Feature := []
  comparison : Comparison := .other
  vedic : Bool := false

def nominal (x : Input) (e : Edit) : Nominal :=
  {word := x.word,sense := x.sense,origin := x.origin,feminine := x.feminine,
   sourceId := x.source,resultId := x.target,output := e}

def Same (x : Input) := x.target = x.source

/-! A report can be witnessed by any strictly earlier transmission.
List order has no effect. The subject of karman is an action rather
than the utterance, so the second rule must follow the edge. -/

def earlier (u : Utterance) (us : List Utterance) :=
  (us.filter fun v => v.time < u.time).map fun v => (v.speaker,v.message)

def record (x : Input) (u : Utterance) : Report :=
  ⟨u.id,u.speaker,u.message,earlier u x.utterances⟩

def scene (x : Input) (e : Edit) : Scene :=
  ⟨nominal x e,x.utterances.map (record x),x.implements⟩

def Heard (x : Input) (u : Utterance) :=
  ∃ v ∈ x.utterances, v.time < u.time ∧ v.speaker ≠ u.speaker ∧ v.message = u.message

def Relayed (x : Input) (id : Nat) :=
  ∃ u ∈ x.utterances, u.id = id ∧ Heard x u

def CarriedOut (x : Input) :=
  ∃ id, Relayed x id ∧ (x.source,id) ∈ x.implements

theorem prior_iff (x : Input) (u : Utterance) :
    prior (record x u) ↔ Heard x u := by
  simp only [prior,record,earlier,List.mem_map,List.mem_filter,decide_eq_true_eq,
    Prod.mk.injEq,Heard]
  constructor
  · rintro ⟨_,d,v,⟨i,t⟩,rfl,m⟩
    exact ⟨v,i,t,d,m⟩
  · rintro ⟨v,i,t,d,m⟩
    exact ⟨_,d,v,⟨i,t⟩,rfl,m⟩

def May (e : Edit) (s : Suffix) := e = .append s ∨ e = .plain

theorem speech_iff (x : Input) (e : Edit) :
    speech (scene x e) = true ↔
    Same x ∧ x.word = .vac ∧ Relayed x x.source ∧ May e .thak := by
  rw [exactSpeech.iff_spec,speechSpec]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  simp only [scene,List.mem_map,Relayed]
  constructor
  · rintro ⟨_,⟨u,i,rfl⟩,p,h⟩
    exact ⟨u,i,h,(prior_iff ..).mp p⟩
  · rintro ⟨u,i,h,p⟩
    exact ⟨_,⟨u,i,rfl⟩,(prior_iff ..).mpr p,h⟩

theorem compliance_iff (x : Input) (e : Edit) :
    compliance (scene x e) = true ↔
    CarriedOut x ∧ Same x ∧ x.word = .karman ∧ May e .aN := by
  rw [exactCompliance.iff_spec,complianceSpec]
  apply and_congr_left
  intro _
  simp only [scene,List.mem_map,CarriedOut,Relayed]
  constructor
  · rintro ⟨_,⟨u,i,rfl⟩,p,h⟩
    exact ⟨_,⟨u,i,rfl,(prior_iff ..).mp p⟩,h⟩
  · rintro ⟨_,⟨u,i,rfl,p⟩,h⟩
    exact ⟨_,⟨u,i,rfl⟩,(prior_iff ..).mpr p,h⟩

/-! The duration comparison is local to the colour in question.
A surviving bearer witnesses a transient hue, even without a dye. -/

def temporary (x : Input) :=
  x.histories.any fun h => h.colour == x.source && decide (h.loss < h.bearerEnd)

def Passing (x : Input) :=
  ∃ h ∈ x.histories, h.colour = x.source ∧ h.loss < h.bearerEnd

def Paint (x : Input) :=
  (x.word = .lohita ∧ x.sense = .jewel) ∨
  ((x.word = .lohita ∨ x.word = .kala) ∧ x.sense = .colour ∧
    (Passing x ∨ x.source ∈ x.dyes))

def coloured (x : Input) (e : Edit) :=
  let q : Colour := ⟨nominal x e,temporary x,x.dyes.contains x.source⟩
  colourRun .jewel q || colourRun .transient q || colourRun .dyed q || colourRun .black q

theorem coloured_iff (x : Input) (e : Edit) :
    coloured x e = true ↔ Same x ∧ Paint x ∧ May e .kan := by
  have t : temporary x = true ↔ Passing x := by simp [temporary,Passing,List.any_eq_true]
  simp only [coloured,Bool.or_eq_true,exactJewel.iff_spec,exactTransient.iff_spec,
    exactDyed.iff_spec,exactBlack.iff_spec,jewelSpec,transientSpec,dyedSpec,
    blackSpec,colourChoice,nominal,self,t,List.contains_iff_mem,Same,May,Paint]
  constructor
  · rintro (((⟨⟨s,w,e⟩,j⟩|⟨⟨s,w,e⟩,c,t⟩)|⟨⟨s,w,e⟩,c,d⟩)|⟨⟨s,w,e⟩,c,b⟩)
    · exact ⟨s,.inl ⟨w,j⟩,e⟩
    · exact ⟨s,.inr ⟨.inl w,c,.inl t⟩,e⟩
    · exact ⟨s,.inr ⟨.inl w,c,.inr d⟩,e⟩
    · exact ⟨s,.inr ⟨.inr w,c,b⟩,e⟩
  · rintro ⟨s,⟨w,j⟩|⟨w|w,c,b⟩,e⟩
    · exact .inl (.inl (.inl ⟨⟨s,w,e⟩,j⟩))
    · rcases b with t|d
      · exact .inl (.inl (.inr ⟨⟨s,w,e⟩,c,t⟩))
      · exact .inl (.inr ⟨⟨s,w,e⟩,c,d⟩)
    · exact .inr ⟨⟨s,w,e⟩,c,b⟩

/-! The plain alternative belongs to a particular construction.
An absent licence never adds it. The purpose relations can cross
reference IDs, unlike the lexical svārtha rules. -/

def fixed (x : Input) (e : Edit) :=
  let q := nominal x e
  covering q || fixedKha q || bearer q || follower q || fish q

def Required (x : Input) (e : Edit) :=
  Same x ∧
  ((x.word = .brhati ∧ x.sense = .covering ∧ e = .append .kan) ∨
   ((x.word = .asadaksa ∨ x.word = .asitangu ∨ x.word = .alamkarman ∨
     x.word = .alampurusa ∨ x.origin = .member .adhi .tatpurusa) ∧ e = .append .kha) ∨
   ((∃ k, x.origin = .member .jati k) ∧ x.sense = .classBearer ∧ e = .append .cha) ∨
   (x.word = .anugadin ∧ e = .append .thak) ∨
   (x.word = .visarin ∧ x.sense = .fish ∧ e = .append .aN))

theorem fixed_iff (x : Input) (e : Edit) :
    fixed x e = true ↔ Required x e := by
  simp only [fixed,Bool.or_eq_true,exactCover.iff_spec,exactFixedKha.iff_spec,
    exactBearer.iff_spec,exactFollower.iff_spec,exactFish.iff_spec,coveringSpec,
    fixedSpec,bearerSpec,followerSpec,fishSpec,self,nominal,Required,Same,
    or_assoc,and_or_left,and_left_comm (a := x.word = .anugadin)]

def variableEnd (x : Input) (e : Edit) :=
  let q := nominal x e
  variableKha q || peer q || fourWords q || deva q || avi q || herb q || clay q

def OptionalEnd (x : Input) (e : Edit) :=
  Same x ∧
  ((x.origin = .anc ∧ (x.sense = .direction → x.feminine = false) ∧ May e .kha) ∨
   (x.origin = .member .sthana .bahuvrihi ∧ x.sense = .equivalentRank ∧ May e .cha) ∨
   ((x.word = .ananta ∨ x.word = .avasatha ∨ (x.word = .itiHa ∧ x.sense = .tradition) ∨
     x.word = .bhesaja) ∧ May e .nya) ∨
   (x.word = .deva ∧ May e .tal) ∨
   (x.word = .avi ∧ May e .ka) ∨
   (x.word = .osadhi ∧ x.sense ≠ .classItself ∧ May e .aN) ∨
   (x.word = .mrd ∧ May e .tikan))

theorem variable_iff (x : Input) (e : Edit) :
    variableEnd x e = true ↔ OptionalEnd x e := by
  simp only [variableEnd,Bool.or_eq_true,exactAnc.iff_spec,exactPeer.iff_spec,
    exactFour.iff_spec,exactDeva.iff_spec,exactAvi.iff_spec,exactHerb.iff_spec,
    exactClay.iff_spec,ancSpec,peerSpec,fourWordsSpec,devaSpec,aviSpec,herbSpec,
    claySpec,self,nominal,OptionalEnd,Same,May,or_assoc,← and_or_left]

def purposeEnd (x : Input) (e : Edit) :=
  let q : Context := ⟨nominal x e,x.role,x.facts⟩
  purpose .deity q || purpose .guest q

def Intended (x : Input) (e : Edit) :=
  x.role = .dative ∧ Fact.forUseOf x.target x.source ∈ x.facts ∧
  (((∃ k, x.origin = .member .devata k) ∧ May e .yat) ∨
   (x.word = .atithi ∧ May e .nya))

theorem purpose_iff (x : Input) (e : Edit) :
    purposeEnd x e = true ↔ Intended x e := by
  simp only [purposeEnd,Bool.or_eq_true,exactDeity.iff_spec,exactGuest.iff_spec,
    deitySpec,guestSpec,isFor,Intended,nominal,May,and_assoc,← and_or_left]

def scale (x : Input) (e : Edit) :=
  let q : Degree := ⟨nominal x e,x.features,x.ending,x.comparison,x.vedic⟩
  compareRun false q || compareRun true q

def ComparisonBase (x : Input) :=
  Same x ∧ (x.ending = .tarap ∨ x.ending = .tamap) ∧
  (.kim ∈ x.features ∨ .endsE ∈ x.features ∨ .tin ∈ x.features ∨
    .indeclinable ∈ x.features) ∧
  (x.comparison = .action ∨ x.comparison = .quality)

def Compared (x : Input) (e : Edit) :=
  ComparisonBase x ∧ (e = .append .amuLong ∨ (x.vedic = true ∧ e = .append .amuShort))

theorem scale_iff (x : Input) (e : Edit) :
    scale x e = true ↔ Compared x e := by
  simp only [scale,Bool.or_eq_true,exactLong.iff_spec,exactVedic.iff_spec,
    longSpec,vedicSpec,← and_or_left]
  constructor
  · rintro ⟨h,a|⟨v,b|a⟩⟩
    · exact ⟨h,.inl a⟩
    · exact ⟨h,.inr ⟨v,b⟩⟩
    · exact ⟨h,.inl a⟩
  · rintro ⟨h,a|⟨v,b⟩⟩
    · exact ⟨h,.inl a⟩
    · exact ⟨h,.inr ⟨v,.inl b⟩⟩

def permit (x : Input) (e : Edit) :=
  if x.ending == .other then
    fixed x e || variableEnd x e || purposeEnd x e || coloured x e ||
      speech (scene x e) || compliance (scene x e)
  else scale x e

def Grants (x : Input) (e : Edit) :=
  Compared x e ∨
  (x.ending = .other ∧
    (Required x e ∨ OptionalEnd x e ∨ Intended x e ∨ (Same x ∧ Paint x ∧ May e .kan) ∨
     (Same x ∧ x.word = .vac ∧ Relayed x x.source ∧ May e .thak) ∨
     (CarriedOut x ∧ Same x ∧ x.word = .karman ∧ May e .aN)))

theorem permit_iff (x : Input) (e : Edit) :
    permit x e = true ↔ Grants x e := by
  by_cases h : x.ending = .other
  · have c : ¬ Compared x e := by simp [Compared,ComparisonBase,h]
    simp [permit,Grants,c,h,fixed_iff,variable_iff,purpose_iff,coloured_iff,
      speech_iff,compliance_iff,or_assoc]
  · simp [permit,Grants,h,scale_iff]

def inventory : List Edit :=
  [.plain,.append .kan,.append .kha,.append .cha,.append .amuLong,.append .amuShort,
   .append .thak,.append .aN,.append .nya,.append .yat,.append .tal,.append .ka,.append .tikan]

def edits (x : Input) := inventory.filter (permit x)

theorem supported {x : Input} {e : Edit} (h : Grants x e) : e ∈ inventory := by
  rcases h with ⟨_,rfl|⟨_,rfl⟩⟩|⟨_,h|h|h|⟨_,_,h⟩|⟨_,_,_,h⟩|⟨_,_,_,h⟩⟩
  · decide
  · decide
  · rcases h with ⟨_,⟨_,_,rfl⟩|⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,rfl⟩|⟨_,_,rfl⟩⟩ <;> decide
  · rcases h with ⟨_,⟨_,_,h⟩|⟨_,_,h⟩|⟨_,h⟩|⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩|⟨_,h⟩⟩ <;>
      rcases h with rfl|rfl <;> decide
  · rcases h with ⟨_,_,⟨_,h⟩|⟨_,h⟩⟩ <;> rcases h with rfl|rfl <;> decide
  all_goals rcases h with rfl|rfl <;> decide

theorem edits_iff (x : Input) (e : Edit) : e ∈ edits x ↔ Grants x e := by
  rw [edits,List.mem_filter,permit_iff]
  exact and_iff_right_of_imp supported

theorem once (x : Input) : (edits x).Nodup :=
  List.Pairwise.filter _ (by decide : inventory.Nodup)

/-! Read the effective markers and the residue separately. In
particular kan and ka have the same body but neither supplies kit.
The k of ṭhak and the initial ñ of ñya are no longer in the residue. -/

def signs : Edit → List Mark
  | .append .nya => [.ny]
  | .append .aN => [.nn]
  | .append .thak => [.k]
  | _ => []

def residue : Edit → Text
  | .append .kan | .append .ka => ['k','a']
  | .append .kha => ['K','a']
  | .append .cha => ['C','a']
  | .append .amuLong => ['A','m']
  | .append .amuShort => ['a','m']
  | .append .thak => ['W','a']
  | .append .aN => ['a']
  | .append .nya | .append .yat => ['y','a']
  | .append .tal => ['t','a']
  | .append .tikan => ['t','i','k','a']
  | _ => []

def exponent : Edit → Text
  | .append .kha => ['I','n','a']
  | .append .cha => ['I','y','a']
  | e => residue e

def expansion (e : Edit) : EndingChanges.Initial :=
  ⟨.otherAffix,residue e,[],KinName.expand (residue e)⟩

def expose (e : Edit) :=
  if EndingChanges.initialRun (expansion e) then (expansion e).output else residue e

theorem expanding (e : Edit) :
    EndingChanges.initialRun (expansion e) = true ↔ e = .append .kha ∨ e = .append .cha := by
  rw [EndingChanges.exactInitial.iff_spec]
  cases e with
  | append s =>
    cases s <;> simp [EndingChanges.InitialChange,expansion,residue,KinName.expand,
      EndingChanges.targets] <;> rfl
  | _ => simp [EndingChanges.InitialChange,expansion,residue]

theorem expose_eq (e : Edit) : expose e = exponent e := by
  unfold expose
  by_cases h : e = .append .kha ∨ e = .append .cha
  · rw [if_pos ((expanding _).mpr h)]
    rcases h with rfl|rfl <;> rfl
  · rw [if_neg (mt (expanding _).mp h)]
    cases e with
    | append s => cases s <;> simp_all [exponent]
    | _ => rfl

def Trigger (e : Edit) :=
  e = .append .nya ∨ e = .append .aN ∨ e = .append .thak

def site (e : Edit) (p : Focus) (z : Text) :=
  probe (signs e) (expose e) p z

def check (e : Edit) (p : Focus) (z : Text) :=
  VerbAlternation.initialRun (site e p z) || VerbAlternation.kitRun (site e p z)

def RaisedAt (p : Focus) (z : Text) :=
  ∃ g, VerbAlternation.Raised p.trial g ∧ z = p.pre ++ (g ++ p.post)

theorem check_iff (e : Edit) (p : Focus) (z : Text) :
    check e p z = true ↔ Trigger e ∧
      (∀ c ∈ p.pre, c ∉ Batch.B175.vowels) ∧ RaisedAt p z := by
  have marks : (Mark.ny ∈ signs e ∨ .nn ∈ signs e) ∨ .k ∈ signs e ↔ Trigger e := by
    cases e with
    | append s => cases s <;> simp [Trigger,signs]
    | _ => simp [Trigger,signs]
  simp only [check,Bool.or_eq_true,VerbAlternation.exactInitial.iff_spec,
    VerbAlternation.exactKit.iff_spec,VerbAlternation.Initial,VerbAlternation.Kit,
    VerbAlternation.Marked,site,probe,true_and,← or_and_right,marks]
  rfl

def grade (s : Text) (e : Edit) : Option (Focus × Text) :=
  (seek s).bind fun p => if check e p p.change then some (p,p.change) else none

def Proposal (s : Text) (e : Edit) (p : Focus) (z : Text) :=
  Trigger e ∧ Fits s p ∧ RaisedAt p z

theorem grade_iff (s : Text) (e : Edit) (p : Focus) (z : Text) :
    grade s e = some (p,z) ↔ Proposal s e p z := by
  have exactChange (u : Text) : RaisedAt p u ↔
      p.trial ∈ Batch.B175.vowels ∧ u = p.change := by
    change VerbAlternation.RaisedSite (site e p u) ↔ _
    rw [← VerbAlternation.raiseSite_iff]
    simp only [VerbAlternation.raiseSite,site,probe,Bool.and_eq_true,List.contains_iff_mem,
      beq_iff_eq,Focus.change]
  simp only [grade,Option.bind_eq_some,Option.ite_none_right_eq_some,Option.some.injEq,
    Prod.mk.injEq,seek_iff,check_iff]
  constructor
  · rintro ⟨_,f,⟨t,_,r⟩,rfl,rfl⟩
    exact ⟨t,f,r⟩
  · rintro ⟨t,f,r⟩
    have h := ((exactChange z).mp r).2
    subst z
    exact ⟨p,f,⟨t,f.2.1,r⟩,rfl,rfl⟩

abbrev Grade := Option (Focus × Text)

/-- Even when no position is marked, characterize the result by
all possible placements. This also covers an input with no vowel. -/
def Realized (s : Text) (e : Edit) (ending : Text) (g : Grade) :=
  ending = exponent e ∧ ∀ p z, g = some (p,z) ↔ Proposal s e p z

theorem realized_iff (s : Text) (e : Edit) (ending : Text) (g : Grade) :
    Realized s e ending g ↔ ending = expose e ∧ g = grade s e := by
  rw [Realized,expose_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h
    cases c : grade s e with
    | some pq =>
      rcases pq with ⟨p,z⟩
      exact (h ..).mpr ((grade_iff ..).mp c)
    | none =>
      cases g with
      | none => rfl
      | some pq =>
        rcases pq with ⟨p,z⟩
        have contra := (grade_iff ..).mpr ((h p z).mp rfl)
        rw [c] at contra
        contradiction
  · rintro rfl p z
    exact grade_iff s e p z

def run (x : Input) := (edits x).map fun e => (e,expose e,grade x.stem e)

-- connects: Panini.Certified.PrefixMeanings | Panini.Certified.EndingChanges | run_iff | The compulsory and optional kha and cha grants expose different consonants for īna and īya.
-- connects: Panini.Certified.PrefixMeanings | Panini.Certified.VerbAlternation | run_iff | A dative guest or relayed message can trigger first-vowel grade while its unextended alternative cannot.
theorem run_iff (x : Input) (e : Edit) (ending : Text) (g : Grade) :
    (e,ending,g) ∈ run x ↔ Grants x e ∧ Realized x.stem e ending g := by
  simp only [run,List.mem_map,edits_iff,Prod.mk.injEq,realized_iff]
  constructor
  · rintro ⟨_,h,rfl,rfl,rfl⟩
    exact ⟨h,rfl,rfl⟩
  · rintro ⟨h,rfl,rfl⟩
    exact ⟨e,h,rfl,rfl,rfl⟩

theorem distinct_edits (x : Input) : ((run x).map Prod.fst).Nodup := by
  simpa [run,Function.comp_def] using once x

/-! Two inversions. The same utterance that licenses ṭhak on vāc
must be found at the other end of the edge licensing aṇ on karman.
If the referent changes, only the two dative routes in this slice
survive. Both expose ya but only the guest route grades the stem. -/

def message (x : Input) (id : Nat) : Input :=
  {x with stem := "vAc".toList, word := .vac, origin := .other, source := id, target := id}

theorem transmission (x : Input) (w : x.word = .karman) (n : x.ending = .other) :
    Edit.append .aN ∈ edits x ↔
    Same x ∧ ∃ id, (x.source,id) ∈ x.implements ∧ Edit.append .thak ∈ edits (message x id) := by
  have m (id : Nat) : Edit.append .thak ∈ edits (message x id) ↔ Relayed x id := by
    simp [edits_iff,Grants,Compared,ComparisonBase,Required,OptionalEnd,Intended,May,
      Same,message,n,Relayed,Heard]
  simp only [m]
  simp [edits_iff,Grants,Compared,ComparisonBase,Required,OptionalEnd,Intended,May,
    w,n,CarriedOut,and_comm]

theorem changed_iff (x : Input) (e : Edit) (h : x.target ≠ x.source) :
    Grants x e ↔ x.ending = .other ∧ Intended x e := by
  simp [Grants,Compared,ComparisonBase,Required,OptionalEnd,Same,h]

theorem guest_iff (x : Input) (h : x.target ≠ x.source) (p : Focus) (z : Text) :
    (∃ e, (e,['y','a'],some (p,z)) ∈ run x) ↔
    x.ending = .other ∧ x.role = .dative ∧ Fact.forUseOf x.target x.source ∈ x.facts ∧
    x.word = .atithi ∧ Fits x.stem p ∧ RaisedAt p z := by
  constructor
  · rintro ⟨e,a⟩
    obtain ⟨g,_,r⟩ := (run_iff ..).mp a
    obtain ⟨t,f,q⟩ := (r p z).mp rfl
    obtain ⟨n,d,b,l⟩ := (changed_iff _ _ h).mp g
    refine ⟨n,d,b,?_,f,q⟩
    rcases l with ⟨_,rfl|rfl⟩|⟨w,_⟩
    · simp [Trigger] at t
    · simp [Trigger] at t
    · exact w
  · rintro ⟨n,d,b,w,f,q⟩
    have g : Grants x (.append .nya) :=
      (changed_iff _ _ h).mpr ⟨n,d,b,.inr ⟨w,.inl rfl⟩⟩
    refine ⟨.append .nya,(run_iff ..).mpr ⟨g,(realized_iff ..).mpr ⟨rfl,Eq.symm ?_⟩⟩⟩
    exact (grade_iff ..).mpr ⟨.inl rfl,f,q⟩

theorem ungraded (s : Text) (e : Edit) (v : VrddhiStem.Voiced s) :
    grade s e = none ↔ ¬ Trigger e := by
  obtain ⟨p,h⟩ := VrddhiStem.located s v
  have f := (seek_iff ..).mp h
  have r : RaisedAt p p.change := by
    change VerbAlternation.RaisedSite (site e p p.change)
    rw [← VerbAlternation.raiseSite_iff]
    simp [VerbAlternation.raiseSite,site,probe,Focus.change,f.2.2]
  have c : check e p p.change = true ↔ Trigger e := by
    rw [check_iff,and_iff_left ⟨f.2.1,r⟩]
  simp [grade,h,c]

theorem deity_iff (x : Input) (h : x.target ≠ x.source) (v : VrddhiStem.Voiced x.stem) :
    (∃ e, (e,['y','a'],none) ∈ run x) ↔
    x.ending = .other ∧ x.role = .dative ∧ Fact.forUseOf x.target x.source ∈ x.facts ∧
    ∃ k, x.origin = .member .devata k := by
  constructor
  · rintro ⟨e,a⟩
    obtain ⟨g,r⟩ := (run_iff ..).mp a
    obtain ⟨y,t⟩ := (realized_iff ..).mp r
    have un := (ungraded _ _ v).mp t.symm
    obtain ⟨n,d,b,l⟩ := (changed_iff _ _ h).mp g
    refine ⟨n,d,b,?_⟩
    rcases l with ⟨o,_⟩|⟨_,rfl|rfl⟩
    · exact o
    · exact False.elim (un (.inl rfl))
    · rw [expose_eq] at y
      contradiction
  · rintro ⟨n,d,b,o⟩
    have g : Grants x (.append .yat) :=
      (changed_iff _ _ h).mpr ⟨n,d,b,.inl ⟨o,.inl rfl⟩⟩
    refine ⟨.append .yat,(run_iff ..).mpr ⟨g,(realized_iff ..).mpr ⟨rfl,Eq.symm ?_⟩⟩⟩
    exact (ungraded _ _ v).mpr (by simp [Trigger])

/-! Checks on the contrasts in the cited local readings. The times
and IDs are constructed data. All results precede further stem work. -/

private def guest : Input :=
  {stem := "atiTi".toList,word := .atithi,source := 3,target := 9,
   role := .dative,facts := [.forUseOf 9 3]}

private def divine : Input :=
  {guest with stem := "devatA".toList,word := .other,origin := .member .devata .other}

theorem purpose_controls :
    run guest =
      [(.plain,[],none),
       (.append .nya,['y','a'],some (⟨[],'a',"tiTi".toList⟩,"AtiTi".toList))] ∧
    run divine = [(.plain,[],none),(.append .yat,['y','a'],none)] ∧
    run {guest with facts := [.forUseOf 3 9]} = [] ∧
    run {divine with role := .nominative} = [] ∧
    run {divine with word := .deva,origin := .other} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private def act : Input :=
  {stem := "karman".toList,word := .karman,source := 11,target := 11,
   utterances := [⟨8,1,7,5⟩,⟨4,2,7,2⟩,⟨6,1,3,1⟩], implements := [(11,8)]}

theorem reports :
    run act =
      [(.plain,[],none),
       (.append .aN,['a'],some (⟨['k'],'a',"rman".toList⟩,"kArman".toList))] ∧
    run (message act 8) =
      [(.plain,[],none),
       (.append .thak,['W','a'],some (⟨['v'],'A',['c']⟩,"vAc".toList))] ∧
    run {act with implements := [(11,4)]} = [] ∧
    run {act with utterances := [⟨8,1,7,5⟩,⟨4,2,7,6⟩]} = [] ∧
    run {act with utterances := [⟨8,1,7,5⟩,⟨4,1,7,2⟩]} = [] ∧
    run {act with utterances := [⟨8,1,7,5⟩,⟨4,2,3,2⟩]} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private def red : Input :=
  {stem := "lohita".toList,word := .lohita,sense := .colour,source := 4,target := 4}

theorem colours :
    edits red = [] ∧
    edits {red with sense := .jewel} = [.plain,.append .kan] ∧
    edits {red with word := .kala,sense := .jewel} = [] ∧
    edits {red with histories := [⟨7,2,5⟩,⟨4,5,5⟩]} = [] ∧
    edits {red with histories := [⟨4,2,5⟩]} = [.plain,.append .kan] ∧
    edits {red with dyes := [4]} = [.plain,.append .kan] ∧
    edits {red with histories := [⟨4,2,5⟩],dyes := [4]} = [.plain,.append .kan] ∧
    edits {red with stem := "kAla".toList,word := .kala,dyes := [4]} =
      [.plain,.append .kan] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def degree : Input :=
  {stem := "pacatitara".toList,source := 1,target := 1,ending := .tarap,
   features := [.tin],comparison := .action}

private def classWord : Input :=
  {stem := "jAti".toList,source := 2,target := 2,
   origin := .member .jati .other,sense := .classBearer}

private def direction : Input :=
  {stem := "prAc".toList,source := 2,target := 2,origin := .anc,sense := .direction}

theorem strength :
    run degree = [(.append .amuLong,['A','m'],none)] ∧
    run {degree with vedic := true} =
      [(.append .amuLong,['A','m'],none),(.append .amuShort,['a','m'],none)] ∧
    run {degree with comparison := .substance,vedic := true} = [] ∧
    run classWord = [(.append .cha,['I','y','a'],none)] ∧
    run {classWord with sense := .classItself} = [] ∧
    run direction = [(.plain,[],none),(.append .kha,['I','n','a'],none)] ∧
    run {direction with feminine := true} = [] ∧
    edits {direction with feminine := true,sense := .other} = [.plain,.append .kha] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.PreverbReadings
