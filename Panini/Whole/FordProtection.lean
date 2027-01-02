import Panini.Whole.FordSight
import Panini.Whole.FordContact
import Panini.Certified.Declension
import Panini.Certified.Opening
import Panini.Certified.PronounScope
import Panini.Certified.NasalPositions

/-!
# Which ī stands before avatāram?

Compare two nominative histories on the ordinary matup branch of Gomati.
In the feminine singular, ṅīp survives loss of the s of su. In the neuter
dual there is no ṅīp. The long śī substitute for au loses its ś and does
not supply a strong ending for num. The resulting homographs differ at
the very same contact with a. The dual is a contrast at that boundary
only. It is never admitted as a subject of the singular paśyati here.

The input is an analysed possessor, with its own gender and count.
The genitive or locative in the possessive paraphrase is internal to
matup. For the sentence we take only the agent of seeing. Its role in
that sentence determines whether the spoken final has locative sense.
The designation check also accepts hypothetical locative readings for
contrast, without deriving a locative paradigm. Follow Certified.Opening
for the ordinary inventory of 1.1.11–19, and FordContact for the two
unprotected routes, including its choice of t copying. No pluta, other
possessive affixes, names, Vedic treatments or accent.

The marker and feminine derivations are documented in GomatiMarks,
GomatiWord. Compare PartNasal on the distinction of ṅīp and long śī.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.70.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.125.htm
-/

namespace Panini.Whole.FordProtection
open Batch Certified
open Derivation
open Gomati (Item Claim)
open Declension (Gender)
open CaseAssignment (Role)

inductive Source where
  | ngip | dual
  deriving DecidableEq

/-- Here the host is the nominal in mat before the possible late change
to vat. It has its own history of u and p, lost from the printed stem. -/
def stem (i : Item) : B163.Stem :=
  (i.sounds ++ [Sound.m,.a,.t]).map B163.Phone.listed

def marks : List Sound :=
  Gomati.history.filterMap fun c => if c = 'u' then some .u
    else if c = 'p' then some .p else none

theorem host (i : Item) :
    Integration.Nasal.spell (stem i) = i.text ++ Gomati.heard ∧ marks = [.u,.p] := by
  obtain ⟨_,_,_,_,hist,heard,_⟩ := Gomati.retained
  rw [marks,hist,heard]
  cases i <;> exact ⟨rfl,rfl⟩

def strong (short : Bool) :=
  let q : PronounScope.Nominal := ⟨.neuter,if short then .shi else .other⟩
  PronounScope.endingRule .substitute q || PronounScope.endingRule .ordinary q

theorem strong_iff (short : Bool) : strong short = true ↔ short = true := by
  simp only [strong,Bool.or_eq_true,PronounScope.exactShi.iff_spec,PronounScope.shiSpec,
    PronounScope.exactSut.iff_spec,PronounScope.sutSpec]
  cases short <;> simp

open NasalPositions in
def marked (i : Item) (short : Bool) : NasalPositions.Source :=
  ⟨stem i,.nonRoot,marks,false,if strong short then .strong else .weakCase⟩

def environment (i : Item) (short : Bool) : NasalPositions.Environ :=
  ⟨stem i,true,some .direct,[if short then .listed .i else .ii],strong short,false,false⟩

def noN (i : Item) (short : Bool) :=
  (NasalPositions.markerN (marked i short)).isEmpty &&
    (NasalPositions.strongN (environment i short)).isEmpty

/-- A short śi control uses the very same matup history. It would put
n before t. With long śī neither the uk marker nor neuter gender suffices. -/
theorem noN_iff (i : Item) (short : Bool) : noN i short = true ↔ short = false := by
  have first (ys : B163.Stem) :
      ys ∈ NasalPositions.markerN (marked i short) ↔
        NasalPositions.MarkerN ⟨marked i short,ys⟩ :=
    (CompoundGender.check_iff NasalPositions.markerN ⟨marked i short,ys⟩).symm.trans (NasalPositions.exactMarker.iff_spec _)
  have second (ys : B163.Stem) :
      ys ∈ NasalPositions.strongN (environment i short) ↔
        NasalPositions.StrongN ⟨environment i short,ys⟩ :=
    (CompoundGender.check_iff NasalPositions.strongN ⟨environment i short,ys⟩).symm.trans (NasalPositions.exactStrong.iff_spec _)
  rw [noN,Bool.and_eq_true,List.isEmpty_iff,List.isEmpty_iff,
    List.eq_nil_iff_forall_not_mem,List.eq_nil_iff_forall_not_mem]
  cases short with
  | false =>
    have h := Bool.eq_false_iff.mpr (fun v => Bool.false_ne_true ((strong_iff _).mp v))
    simp only [first,second]
    simp [NasalPositions.MarkerN,NasalPositions.StrongN,marked,environment,h]
  | true =>
    refine iff_of_false (fun k => k.1 (B163.num (stem i)) ((first _).mpr ?_)) (by decide)
    refine ⟨by rw [marked,if_pos ((strong_iff true).mpr rfl)],
      .inr ⟨.inl ?_,.inl rfl⟩,?_⟩
    · simp [marked,(host i).2]
    · change Augments.Augmented (stem i) (B163.num (stem i))
      cases i <;> rw [← Augments.num_ok] <;> decide

def teaching : List B008.Phone := [.c .sh,B008.oral .ii]
def pieces := Markers.parse (.affix false true) teaching
def residue := Markers.audible pieces

def start : ItMarkers.Site :=
  {domain := .affix false true,text := teaching,pos := 0,span := [.c .sh]}

def deletion : ItMarkers.Deletion :=
  ⟨(pieces.map Markers.Event.piece).map ItMarkers.block,residue⟩

def supplies (b : String) (g : Gender) :=
  Feminines.inflect ⟨.stem,b,.nom,.du,b,"au"⟩ &&
  Declension.run (.both .du) Declension.dualNeuter ⟨⟨b.data,.other,g⟩,.nom,.du,.replace "śī"⟩ &&
  ItMarkers.affixStart ItMarkers.lashaku start && ItMarkers.erase deletion

theorem supplies_iff (b : String) (g : Gender) :
    supplies b g = true ↔ g = .neuter := by
  have au : Feminines.isInflection ⟨.stem,b,.nom,.du,b,"au"⟩ :=
    ⟨by simp [Feminines.Nominal],rfl⟩
  have sh := (ItMarkers.exactLashaku.iff_spec start).mp rfl
  have erase := (ItMarkers.exactDeletion.iff_spec deletion).mp rfl
  simp only [supplies,Bool.and_eq_true,Feminines.exactSup.iff_spec,au,
    Declension.neuterDual.iff_spec,Declension.neuterSpec,Declension.Slot,
    ItMarkers.exactLashaku.iff_spec,sh,ItMarkers.exactDeletion.iff_spec,erase]
  simp

def dualWord (i : Item) (b : String) : String :=
  b ++ (if Gomati.change i then "vat" else Gomati.heard) ++ Markers.spell residue

theorem dualWord_eq (i : Item) : dualWord i i.text = i.expected := by
  rw [← Gomati.form]
  rfl

def duals (x : Claim) (g : Gender) : List String :=
  (Possess.pipeline.outputs (Gomati.scene x)).filterMap fun y =>
    if y.2 == .matup && supplies (y.1 ++ Gomati.heard) g && noN x.item false
    then some (dualWord x.item y.1) else none

theorem duals_iff (x : Claim) (g : Gender) (w : String) :
    w ∈ duals x g ↔ Gomati.Holds x ∧ g = .neuter ∧ w = x.item.expected := by
  simp only [duals,List.mem_filterMap,Prod.exists,Option.ite_none_right_eq_some,
    Bool.and_eq_true,beq_iff_eq,supplies_iff,noN_iff,Option.some.injEq]
  constructor
  · rintro ⟨b,_,p,⟨⟨rfl,h⟩,_⟩,e⟩
    obtain ⟨k,rfl⟩ := (Gomati.offered _ _).mp p
    exact ⟨k,h,e.symm.trans (dualWord_eq _)⟩
  · rintro ⟨k,h,rfl⟩
    exact ⟨_,_,(Gomati.offered x _).mpr ⟨k,rfl⟩,⟨⟨rfl,h⟩,trivial⟩,dualWord_eq _⟩

def forms (x : Claim) (g : Gender) (n : Nat) : List (Source × String) :=
  (if g == .feminine && Nominal.acceptsNumber .nom n .sg then
    (Gomati.words x).map (Source.ngip,·) else []) ++
  (if Nominal.acceptsNumber .nom n .du then (duals x g).map (Source.dual,·) else [])

def Origin (g : Gender) (n : Nat) : Source → Prop
  | .ngip => g = .feminine ∧ n = 1
  | .dual => g = .neuter ∧ n = 2

theorem forms_iff (x : Claim) (g : Gender) (n : Nat) (a : Source) (w : String) :
    (a,w) ∈ forms x g n ↔ Gomati.Holds x ∧ Origin g n a ∧ w = x.item.expected := by
  cases a <;> simp [forms,List.mem_ite_nil_right,Nominal.number_iff,Nominal.Numbered,
    Gomati.exact,duals_iff,Origin,and_assoc,and_left_comm,and_comm]

/-! ## Reconstructing the analysis before the next a

The spelling already reflects the mat/vat distribution. Neither the
markers nor the source of the final ī can be read off this sequence. -/

def initial (i : Item) :=
  (i.sounds ++ [if Gomati.change i then Sound.v else .m,.a,.t]).map Pragrhya.Phone.listed

def word (i : Item) (a : Source) (role : Role) : Pragrhya.Form :=
  .word (initial i) .longI
    {ending := if a = .dual then .nominalDual else .other, locativeSense := role == .locus}

def render : Pragrhya.Phone → B163.Phone
  | .listed sym => .listed sym
  | .longI => .ii
  | .longA => .aa
  | .longR => .rr
  | .longU => .uu

theorem fidelity {x : Claim} {g : Gender} {n : Nat} {a : Source} {w : String}
    (h : (a,w) ∈ forms x g n) (role : Role) :
    Integration.Nasal.spell ((word x.item a role).sounds.map render) = w := by
  rw [((forms_iff ..).mp h).2.2]
  cases x.item <;> rfl

def nextWord : List Pragrhya.Phone :=
  [.listed .a,.listed .v,.listed .a,.listed .t,.longA,.listed .r,.listed .a,.listed .m]

/-- Invert a proposed designation, retaining which rule could have
supplied it, even if more than one analysis matches. -/
theorem grounds (i : Item) (a : Source) (role : Role) (r : Pragrhya.Rule) :
    Opening.licensed r ⟨word i a role,.other,.marked⟩ = true ↔
      (r = .dual ∧ a = .dual) ∨ (r = .locative ∧ role = .locus) := by
  cases r with
  | dual =>
    change Opening.regularDual ⟨word i a role,nextWord,.marked⟩ = true ↔ _
    rw [Opening.exactDual.iff_spec]
    cases a <;> simp [Opening.regularDualSpec,word,Pragrhya.Form.analysis,Pragrhya.Form.last]
  | _ =>
    simp [Opening.exactAdas.iff_spec,Opening.exactShe.iff_spec,Opening.exactSingle.iff_spec,
      Opening.exactParticleO.iff_spec,Opening.exactVocativeO.iff_spec,Opening.exactUn.iff_spec,
      Opening.exactNasalU.iff_spec,Opening.exactLocative.iff_spec,Opening.meaning,
      Pragrhya.Ground,word,Pragrhya.Form.analysis,Pragrhya.Form.last,Pragrhya.Form.isParticle]

def designation (i : Item) (a : Source) (role : Role) :=
  (Pragrhya.outcomes (word i a role) .other).contains .marked

theorem designation_iff (i : Item) (a : Source) (role : Role) :
    designation i a role = true ↔ a = .dual ∨ role = .locus := by
  rw [designation,List.contains_iff_mem]
  have h := Opening.combine ⟨word i a role,.other,.marked⟩
  simp only [grounds,reduceCtorEq,false_and,false_or] at h
  exact h.trans (by simp [exists_or])

/-- No optional alternative is hidden by the Boolean in this domain. -/
theorem unique (i : Item) (a : Source) (role : Role) :
    Pragrhya.outcomes (word i a role) .other =
      [if a = .dual ∨ role = .locus then .marked else .plain] := by
  have h := designation_iff i a role
  unfold designation at h
  rw [Pragrhya.outcomes_shape] at h ⊢
  simp only [reduceCtorEq,and_false,if_false] at h ⊢
  split at h <;> simp_all

inductive Path where
  | preserve
  | use (route : FordContact.Route) (twice : Bool)
  deriving DecidableEq

def available (m : Bool) : List Path :=
  (if Hiatus.protection (FordContact.kept m) then [.preserve] else []) ++
    (([(.glide,false),(.glide,true),(.apart,false),(.apart,true)] : List FordContact.Reading).filter
      fun p => FordContact.attempt m p.1 p.2).map fun p => .use p.1 p.2

theorem retained_iff (m : Bool) : .preserve ∈ available m ↔ m = true := by
  simp only [available,List.mem_append,List.mem_ite_nil_right,List.mem_singleton,
    List.mem_map,reduceCtorEq,and_false,exists_false,or_false,and_true,
    Hiatus.exactProtection.iff_spec]
  have h : Hiatus.AtTrigger (FordContact.kept m) :=
    ⟨rfl,⟨_,rfl,by decide⟩,⟨_,rfl,by decide⟩,rfl⟩
  rw [Hiatus.ProtectionSpec,and_iff_right h]
  simp [FordContact.kept,Hiatus.longI,Hiatus.preserve,Hiatus.hold]

theorem used_iff (m : Bool) (r : FordContact.Route) (b : Bool) :
    .use r b ∈ available m ↔ FordContact.Front m r b := by
  simp only [available,List.mem_append,List.mem_ite_nil_right,List.mem_singleton,
    List.mem_map,Prod.exists,Path.use.injEq,reduceCtorEq,and_false,false_or,List.mem_filter,
    FordContact.front_iff]
  constructor
  · rintro ⟨_,_,⟨_,h⟩,rfl,rfl⟩
    exact h
  · exact fun h => ⟨r,b,⟨by cases r <;> cases b <;> decide,h⟩,rfl,rfl⟩

def run (x : Claim) (g : Gender) (n : Nat) : List (String × Path) :=
  (forms x g n).flatMap fun p =>
    (available (designation x.item p.1 .agent)).map (p.2,·)

def Allowed (g : Gender) (n : Nat) : Path → Prop
  | .preserve => g = .neuter ∧ n = 2
  | .use r b => g = .feminine ∧ n = 1 ∧ (r = .glide ∨ b = false)

-- connects: Panini.Whole.GomatiWord | Panini.Certified.Opening | run_iff | The same printed ī from feminine ṅīp or neuter dual śī has opposite designation and contact consequences.
-- connects: Panini.Certified.Declension | Panini.Certified.Hiatus | run_iff | Only long śī in the dual branch forces unshortened hiatus before a.
theorem run_iff (x : Claim) (g : Gender) (n : Nat) (w : String) (z : Path) :
    (w,z) ∈ run x g n ↔ Gomati.Holds x ∧ w = x.item.expected ∧ Allowed g n z := by
  simp only [run,List.mem_flatMap,Prod.exists,forms_iff,List.mem_map,Prod.mk.injEq]
  have all (p : Source → Prop) : (∃ a, p a) ↔ p .ngip ∨ p .dual := by
    constructor
    · rintro ⟨a,h⟩
      cases a
      · exact .inl h
      · exact .inr h
    · exact fun h => h.elim (fun k => ⟨_,k⟩) (fun k => ⟨_,k⟩)
  rw [all]
  have d (a : Source) : designation x.item a .agent = decide (a = .dual) := by
    apply Bool.eq_iff_iff.mpr
    simp [designation_iff]
  cases z <;> simp [d,retained_iff,used_iff,FordContact.possibilities,Origin,Allowed,
    and_assoc,and_left_comm,and_comm]

/-! ## Discharging the left-word assumption of FordContact

The guard also checks that the submitted citation is the generated one.
No inference is made from the final character of an arbitrary string. -/

def openAt (x : Claim) (g : Gender) (n : Nat) (role : Role) (w : String) : Bool :=
  (forms x g n).any fun p =>
    p.2 == w && !Hiatus.protection (FordContact.kept (designation x.item p.1 role))

theorem openAt_iff (x : Claim) (g : Gender) (n : Nat) (role : Role) (w : String) :
    openAt x g n role w = true ↔
    Gomati.Holds x ∧ g = .feminine ∧ n = 1 ∧ role ≠ .locus ∧ w = x.item.expected := by
  have gate (m : Bool) : Hiatus.protection (FordContact.kept m) = true ↔ m = true := by
    rw [← retained_iff m]
    simp [available,List.mem_ite_nil_right]
  simp only [openAt,List.any_eq_true,Prod.exists,forms_iff,Bool.and_eq_true,beq_iff_eq,
    Bool.not_eq_true',← Bool.not_eq_true,gate,designation_iff]
  constructor
  · rintro ⟨a,_,⟨k,h,rfl⟩,rfl,free⟩
    cases a
    · exact ⟨k,h.1,h.2,fun e => free (.inr e),rfl⟩
    · exact False.elim (free (.inl rfl))
  · rintro ⟨k,gf,sg,role',rfl⟩
    exact ⟨.ngip,_,⟨k,⟨gf,sg⟩,rfl⟩,rfl,by simp [role']⟩

/-- Recover the actual feminine licence at the word delivered by the
event. Erasing the u of matup from its history loses this derivation. -/
theorem history {e : FordSight.Event} {s : String} {w : Sight.Sentence}
    (h : w ∈ FordSight.clause e s) :
    Gomati.Licensed e.evidence.item.text Gomati.history ∧
    w.1 ∈ Gomati.generate e.evidence Gomati.history ∧
    w.1 ∉ Gomati.generate e.evidence ['p'] ∧
    Pragrhya.outcomes (word e.evidence.item .ngip (FordSight.owner e).target.role) .other =
      [.plain] := by
  obtain ⟨good,p,_,rfl⟩ := (FordSight.clause_iff ..).mp h
  have m := (Gomati.exact e.evidence _).mpr ⟨good.2.2.2.2.1,rfl⟩
  exact ⟨((Gomati.run_iff ..).mp m).2.1,m,by rw [(Gomati.erasure _).1]; simp,
    (unique _ _ _).trans (by rfl)⟩

def checkedJoin (e : FordSight.Event) (w : Sight.Sentence) :=
  if openAt e.evidence .feminine e.agent.count (FordSight.owner e).target.role w.1
  then FordContact.join w else []

-- connects: Panini.Whole.FordSight | Panini.Whole.FordContact | clause_join | Every derived subject passes the independent nominative and protection check, preserving the full list of joins.
theorem clause_join {e : FordSight.Event} {s : String} {w : Sight.Sentence}
    (h : w ∈ FordSight.clause e s) :
    checkedJoin e w = FordContact.join w := by
  have k := (history h).2.1
  obtain ⟨good,_⟩ := (FordSight.clause_iff ..).mp h
  obtain ⟨holds,eq⟩ := (Gomati.exact e.evidence w.1).mp k
  have ready := (openAt_iff e.evidence .feminine e.agent.count
    (FordSight.owner e).target.role w.1).mpr ⟨holds,rfl,good.2.2.1,by change Role.agent ≠ .locus; decide,eq⟩
  simp [checkedJoin,ready]

theorem unchanged (e : FordSight.Event) (s : String) :
    (FordSight.clause e s).flatMap (checkedJoin e) =
    (FordSight.clause e s).flatMap FordContact.join := by
  have eq : (FordSight.clause e s).map (checkedJoin e) =
      (FordSight.clause e s).map FordContact.join :=
    List.map_congr_left (fun _ h => clause_join h)
  simp only [List.flatMap_def,eq]

/-- For every full event output, the three possible choices at the
first contact coincide exactly with the unmarked front calculation.
No other reading with an unshortened protected ī is possible. -/
-- connects: Panini.Whole.FordSight | Panini.Whole.FordContact | front_choices | Invert a whole generated event to recover precisely the same front choices without assuming an unmarked subject.
theorem front_choices {b : Bool} {xs : List ToolRivals.Input} {e : FordSight.Event}
    {w : Sight.Sentence} (h : w ∈ FordSight.run b xs e) :
    checkedJoin e w = FordContact.join w ∧
    (w.1,.preserve) ∉ run e.evidence .feminine e.agent.count ∧
    ∀ r twice, (w.1,.use r twice) ∈ run e.evidence .feminine e.agent.count ↔
      (r,twice) ∈ FordContact.choices := by
  obtain ⟨s,_,p⟩ := List.mem_flatMap.mp h
  obtain ⟨good,_⟩ := (FordSight.clause_iff ..).mp p
  obtain ⟨holds,eq⟩ := (Gomati.exact e.evidence w.1).mp (history p).2.1
  refine ⟨clause_join p,?_,?_⟩
  · simp [run_iff,Allowed]
  · intro r twice
    simp [run_iff,Allowed,FordContact.choices_iff,FordContact.possibilities,
      holds,eq,good.2.2.1]

/-- Genitive and locative possession records both lead to the ordinary
agent. A context that really attributes locative force to ī would block
that same release. -/
theorem controls :
    openAt (Gomati.sample .cow) .feminine 1 .agent "gomatī" = true ∧
    openAt {Gomati.sample .cow with target := .loc} .feminine 1 .agent "gomatī" = true ∧
    openAt (Gomati.sample .cow) .feminine 1 .locus "gomatī" = false ∧
    openAt (Gomati.sample .cow) .feminine 1 .agent "yavamatī" = false ∧
    openAt (Gomati.sample .cow) .neuter 2 .agent "gomatī" = false ∧
    openAt {Gomati.sample .cow with bearer := 9} .feminine 1 .agent "gomatī" = false := by
  decide +kernel

theorem contrast :
    run (Gomati.sample .cow) .feminine 1 =
      [("gomatī",.use .glide false),("gomatī",.use .glide true),("gomatī",.use .apart false)] ∧
    run (Gomati.sample .cow) .neuter 2 = [("gomatī",.preserve)] ∧
    run (Gomati.sample .tree) .neuter 2 = [("vṛkṣavatī",.preserve)] ∧
    run (Gomati.sample .barley) .neuter 2 = [("yavamatī",.preserve)] ∧
    run (Gomati.sample .cow) .feminine 2 = [] ∧
    run (Gomati.sample .cow) .neuter 1 = [] := by decide +kernel

end Panini.Whole.FordProtection
