import Panini.Whole.FordContact
import Panini.Whole.DualVowel
import Panini.Certified.ConsonantChoice
import Panini.Certified.ItMarkers
import Panini.Certified.Opening
import Panini.Certified.SoundRestrictions
import Panini.Certified.SibilantLimits

/-!
# The right edge of a masculine short-a accusative before paśyati

The caller supplies an ordinary stem body (without thematic a) and number.
The paradigm supplies the full word. Only its contact with a separate,
immediately following paśyati in ordinary saṃhitā is varied. The body is
opaque. We check neither its lexicon nor the left join nor verb-internal
contacts. The outputs omit spaces, accents and orthographic conventions.

Use the continuous-speech window of Certified.Consonants for 8.4.47 even
across a pada boundary. Compare Cardona, *Developments of Nasals in Early
Indo-Aryan*, §9.1.1, pp. 51–52, and the Kāśikā with Nyāsa on 47. Thus
-ānnpaśyati is a prediction of a reading, without claiming independent
attestation of this phrase. We keep the teaching traditions separate.
8.4.50 sees just np before a. Śākalya and the teachers of 52 forbid
doubling here. A stop before a cannot itself double by 47.
* https://repository.dl.itc.u-tokyo.ac.jp/record/27513/files/ggr033003.pdf#page=49
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.47.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.52.htm

We take one forward pass. Singular m has already become anusvāra by
8.3.23. As in Certified.Consonants this accessory is outside the table
of yar targets. A labial yielded later by 8.4.58–59 does not feed back
into 47. Dual au is one diphthong after loss of the ṭ of auṭ. Plural n
remains dental even when a trigger in the opaque body could reach it.
-/

namespace Panini.Whole.FordNumberEdge
open Batch Certified
open B063 (Count)
open B200 (Doubling)

def ending : Count → String
  | .sg => "am"
  | .du => "au"
  | .pl => "ān"

theorem forms_eq (b : String) (n : Count) :
    Grammar.Paradigm.forms b .masc .acc n = [b ++ ending n] := by
  unfold Grammar.Paradigm.forms
  cases (Integration.Retroflex.nasalAfter b == 'R') <;> cases n <;> rfl

def dual : DualVowel.Ending := .dual true false

def marker : ItMarkers.Site :=
  ⟨.affix false true,dual.taught,1,[.c (.stop .retroflex .voiceless)],.mark,.other⟩

def removal : ItMarkers.Deletion :=
  ⟨[.sound (B008.oral .au),.it (.c (.stop .retroflex .voiceless)) []],
    B008.surface marker.domain marker.text⟩

def heard := dual.exposed.headD .accessory

def designation (body : List Pragrhya.Phone) : Opening.DualQuery :=
  ⟨.word body (.listed (heard.base.getD .a)) {ending := .nominalDual},
    [.listed .p,.listed .a,.listed .«ś»,.listed .y,.listed .a,.listed .t,.listed .i],.marked⟩

def DualHistory :=
  DualVowel.pick .acc .du false = some dual ∧ B063.sup dual.cas dual.num = "auṭ" ∧
  ItMarkers.finalSpec marker ∧ ItMarkers.deletionSpec removal ∧
  removal.output.map DualVowel.translate = [heard] ∧ heard = Sandhi.basic .au ∧
  (∀ body, ¬Opening.regularDualSpec (designation body)) ∧
  ∀ o, ¬Sandhi.BeforeVowel Sandhi.ecRows ⟨heard,Sandhi.basic .p,true,o⟩

-- connects: Panini.Certified.ItMarkers | Panini.Certified.Opening | dual_history | After deleting ṭ the dual ends in au and fails the pragṛhya test.
theorem dual_history : DualHistory := by
  refine ⟨rfl,rfl,(ItMarkers.exactFinal.iff_spec _).mp rfl,
    (ItMarkers.exactDeletion.iff_spec _).mp rfl,rfl,rfl,?_,?_⟩
  · intro body
    rw [← Opening.exactDual.iff_spec]
    exact Bool.false_ne_true
  · intro o
    rw [← Sandhi.exactExpansion.iff_spec]
    exact Bool.false_ne_true

open Sibilants in
def dentalEdge (o : Pieces) : Contact :=
  {x := lit .n,y := lit .p,before := [.plain .aa],after := some (lit .a),out := o}

open Sibilants in
def StableN :=
  ∀ o, ¬FinalMSpec (dentalEdge o) ∧ ¬InternalSpec (dentalEdge o) ∧
    ¬NSpec (dentalEdge o) ∧ ¬TukSpec (dentalEdge o) ∧ ¬CopySpec (dentalEdge o)

open Sibilants in
theorem stable_n : StableN := by
  intro o
  rw [← exactFinalM.iff_spec,← exactInternal.iff_spec,← exactN.iff_spec,
    ← exactT.iff_spec,← exactCopy.iff_spec]
  exact ⟨Bool.false_ne_true,Bool.false_ne_true,Bool.false_ne_true,
    Bool.false_ne_true,Bool.false_ne_true⟩

open Sibilants in
def border (b : String) (pl : Bool) : SibilantLimits.Border :=
  {key := b ++ (if pl then "ān" else "am"),last := if pl then .n else .m,
   previous := if pl then .plain .aa else lit .a,nextKey := "paśyati",
   next := lit .p,following := some (lit .a)}

open SibilantLimits in
theorem no_ru (b : String) (pl : Bool) : ¬SourceSpec (border b pl) := by
  rw [← source_iff]
  cases pl
  · have h : (b ++ "am" == "pum") = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have k := congrArg (fun s : String => s.data.reverse.take 2) e
      change (b.data ++ ['a','m']).reverse.take 2 = ['m','u'] at k
      rw [List.reverse_append] at k
      change ['m','a'] = ['m','u'] at k
      contradiction
    simp [source,sam,pum,dental,rcChav,inFoot,men,svatavan,repeated,propose,border,h]
  · have h : (b ++ "ān" == "nṝn") = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have k := congrArg (fun s : String => s.data.reverse.take 2) e
      change (b.data ++ ['ā','n']).reverse.take 2 = ['n','ṝ'] at k
      rw [List.reverse_append] at k
      change ['n','ā'] = ['n','ṝ'] at k
      contradiction
    simp [source,sam,pum,dental,rcChav,inFoot,men,svatavan,repeated,propose,border,h,
      beforeChav,show chav (Sibilants.lit .p) = false from rfl]

open ClusterChanges SoundRestrictions in
theorem final_dental (w : Span) :
    boundary ⟨w,[]⟩ = true ↔ Path w ∧ Keeps w := by
  rw [exactBoundaryVeto.iff_spec]
  simp [AtEdge]

def cluster (s : Doubling) (twice : Bool) : Consonants.CopySite :=
  {left := [some .a],quantity := .long,sound := .n,right := [some .p,some .a],teacher := s,
   replacement := if twice then [(.n,false),(.n,false)] else [(.n,false)]}

open Consonants in
def allowed (s : Doubling) (d : Bool) :=
  let q := cluster s d
  offer directSite q || keepOne .all q || keepOne .long q

open Consonants in
def License (s : Doubling) (d : Bool) :=
  let q := cluster s d
  Double Direct q ∨ Single .all q ∨ Single .long q

open Consonants in
theorem allowed_iff (s : Doubling) (d : Bool) : allowed s d = true ↔ License s d := by
  simp [allowed,License,exactBeforeNonvowel.iff_spec,exactSakalya.iff_spec,
    exactLong.iff_spec,or_assoc]

theorem school (s : Doubling) (d : Bool) :
    License s d ↔ d = false ∨ s = .unrestricted ∨ s = .sakatayana := by
  rw [← allowed_iff]
  cases s <;> cases d <;> decide

open Consonants in
theorem not_three (s : Doubling) (d : Bool) : ¬Single .triple (cluster s d) := by
  rw [← exactThree.iff_spec]
  cases s <;> exact Bool.false_ne_true

open Consonants in
theorem no_loss (out : List Sound) : ¬LossSpec YamPair ⟨.a,.n,.n,true,out⟩ := by
  rw [← exactYam.iff_spec]
  exact Bool.false_ne_true

open Consonants in
theorem single_p (q : CopySite) (tail : Flank) :
    ¬Double Direct {q with sound := .p,right := some .a :: tail} := by
  rw [← exactBeforeNonvowel.iff_spec]
  simp [offer,directSite,show vocal (some .a) = true from rfl]

/-! At 8.4.47 the input to 58–59 is still present. The two proposals
on anusvāra do not specialize the doubling rule. The zero-based addresses
use the pinned text lengths in Certified.ConsonantChoice. Inspection is
parametric in the projections on table sounds, so that no table sound
has to be invented for anusvāra. The side tag distinguishes the readings
even if the projections coincide. -/

open ConsonantChoice in
def view (producer : PlaceInText) (old new : List Sound) (out : Seen × List Sound) :
    Inspection :=
  {observer := ⟨3961,by decide⟩,producer,old,new,out}

open ConsonantChoice in
def NoFeedback :=
  ∀ (old new : List Sound) (out : Seen × List Sound),
    (InspectSpec (view ⟨3818,by decide⟩ old new out) ↔ out = (.new,new)) ∧
    (InspectSpec (view ⟨3972,by decide⟩ old new out) ↔ out = (.old,old)) ∧
    (InspectSpec (view ⟨3973,by decide⟩ old new out) ↔ out = (.old,old))

open ConsonantChoice in
theorem no_feedback : NoFeedback := by
  intro old new out
  simp only [← exactPrior.iff_spec,inspect,readForm,beq_iff_eq]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

open ConsonantChoice in
def NominalM :=
  ∀ z, ¬EndMSpec {x := .m,right := [.p,.a],out := z} ∧
    ¬FinalVoicedSpec {x := .m,right := [.p,.a],out := z}

open ConsonantChoice in
theorem nominal_m : NominalM := by
  intro z
  rw [← exactEndM.iff_spec,← exactFinalVoiced.iff_spec]
  exact ⟨Bool.false_ne_true,Bool.false_ne_true⟩

open ConsonantChoice Consonants in
def RetainsN :=
  (∀ z, ¬FinalVoicedSpec {x := .n,right := [.p,.a],out := z} ∧
    ¬palSpec ⟨.n,.p,false,.pada .other,false,z⟩ ∧
    ¬retroSpec ⟨.n,.p,false,.pada .other,false,z⟩ ∧
    ¬HardContactSpec {x := .n,right := [.p,.a],out := z}) ∧
  ∀ z, ¬AssimilateSpec {input := .bare .n,next := .plain .p,out := z} ∧
    ¬nasalSpec ⟨.bare .n,.p,true,true,z⟩

open ConsonantChoice Consonants in
theorem retains_n : RetainsN := by
  constructor
  · intro z
    rw [← exactFinalVoiced.iff_spec,← exactPalatal.iff_spec,← exactRetroflex.iff_spec,
      ← exactHard.iff_spec]
    exact ⟨Bool.false_ne_true,Bool.false_ne_true,Bool.false_ne_true,Bool.false_ne_true⟩
  · intro z
    rw [← exactNasal.iff_spec,← exactAnusvara.iff_spec]
    exact ⟨Bool.false_ne_true,Bool.false_ne_true⟩

def singularTail (x : B200.Segment) :=
  String.mk ('a' :: FordContact.letter x :: "paśyati".data)

def pluralTail (twice : Bool) :=
  if twice then "ānnpaśyati" else "ānpaśyati"

/-- Check the actual inflected ending against the accusative slot.
The two letters spelling au jointly supply a single sound. -/
def contact (s : Doubling) (n : Count) (w : String) : List String :=
  match DualVowel.pick .acc n false, w.data.reverse with
  | some .am, 'm' :: 'a' :: xs =>
    FordContact.nasals.map fun x => String.mk xs.reverse ++ singularTail x
  | some (.dual true false), 'u' :: 'a' :: xs =>
    if heard == Sandhi.basic .au then [String.mk xs.reverse ++ "aupaśyati"] else []
  | some .shas, 'n' :: 'ā' :: xs =>
    ([false,true].filter (allowed s)).map fun d => String.mk xs.reverse ++ pluralTail d
  | _, _ => []

def bySchool (s : Doubling) (b : String) (n : Count) :=
  (Grammar.Paradigm.forms b .masc .acc n).flatMap (contact s n)

def run := bySchool .unrestricted

theorem contact_eq (s : Doubling) (b : String) (n : Count) :
    contact s n (b ++ ending n) =
    match n with
    | .sg => FordContact.nasals.map fun x => b ++ singularTail x
    | .du => [b ++ "aupaśyati"]
    | .pl => ([false,true].filter (allowed s)).map fun d => b ++ pluralTail d := by
  unfold contact
  rw [String.data_append,List.reverse_append]
  cases n
  · change (FordContact.nasals.map fun x =>
      String.mk b.data.reverse.reverse ++ singularTail x) = _
    rw [List.reverse_reverse]
  · change [String.mk b.data.reverse.reverse ++ "aupaśyati"] = _
    rw [List.reverse_reverse]
  · change (([false,true].filter (allowed s)).map fun d =>
      String.mk b.data.reverse.reverse ++ pluralTail d) = _
    rw [List.reverse_reverse]

theorem bySchool_eq (s : Doubling) (b : String) (n : Count) :
    bySchool s b n =
    match n with
    | .sg => [b ++ "aṃpaśyati",b ++ "ampaśyati"]
    | .du => [b ++ "aupaśyati"]
    | .pl => if s = .unrestricted ∨ s = .sakatayana then
        [b ++ "ānpaśyati",b ++ "ānnpaśyati"] else [b ++ "ānpaśyati"] := by
  rw [bySchool,forms_eq,List.flatMap_singleton,contact_eq]
  cases n
  · rfl
  · rfl
  · cases s <;> rfl

theorem run_eq (b : String) (n : Count) :
    run b n =
    match n with
    | .sg => [b ++ "aṃpaśyati",b ++ "ampaśyati"]
    | .du => [b ++ "aupaśyati"]
    | .pl => [b ++ "ānpaśyati",b ++ "ānnpaśyati"] := by
  rw [run,bySchool_eq]
  cases n <;> rfl

open ClusterChanges in
/-- Retain an arbitrary source span in the evidence for the 8.4.37 veto.
This includes the case of an r immediately before the long ā. -/
def Dental :=
  ∀ w : Span, Path w → (SoundRestrictions.boundary ⟨w,[]⟩ = true ↔ Keeps w)

def Reading (s : Doubling) (b : String) (n : Count) (z : String) : Prop :=
  match n with
  | .sg => NominalM ∧ ¬SibilantLimits.SourceSpec (border b false) ∧ NoFeedback ∧
      ∃ x, FordContact.Nasal x ∧ z = b ++ singularTail x
  | .du => DualHistory ∧ z = b ++ "aupaśyati"
  | .pl => ¬SibilantLimits.SourceSpec (border b true) ∧ StableN ∧ Dental ∧ RetainsN ∧
      ∃ d, License s d ∧ ¬Consonants.Single .triple (cluster s d) ∧
        (d = true → ∀ out, ¬Consonants.LossSpec Consonants.YamPair ⟨.a,.n,.n,true,out⟩) ∧
        z = b ++ pluralTail d

-- connects: Panini.Certified.Sibilants | Panini.Certified.Consonants | bySchool_iff | Distinguish word-final m becoming anusvāra from word-final n retained as a copy target.
theorem bySchool_iff (s : Doubling) (b : String) (n : Count) (z : String) :
    z ∈ bySchool s b n ↔ Reading s b n z := by
  rw [bySchool,forms_eq,List.flatMap_singleton,contact_eq]
  have dental : Dental := fun w h => (final_dental w).trans (and_iff_right h)
  cases n
  · simp only [Reading,List.mem_map,FordContact.nasals_iff,nominal_m,no_ru,
      no_feedback,not_false_eq_true,true_and]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  · simp [Reading,dual_history]
  · simp only [Reading,List.mem_map,List.mem_filter,allowed_iff,no_ru,stable_n,
      dental,retains_n,not_false_eq_true,true_and]
    constructor
    · rintro ⟨d,⟨_,h⟩,e⟩
      exact ⟨d,h,not_three s d,fun _ => no_loss,e.symm⟩
    · rintro ⟨d,h,_,_,e⟩
      exact ⟨d,⟨by cases d <;> decide,h⟩,e.symm⟩

theorem run_iff (b : String) (n : Count) (z : String) :
    z ∈ run b n ↔ Reading .unrestricted b n z :=
  bySchool_iff ..

/-- Inspect the ending from the right, then validate the whole guess.
The spelling of the opaque body need not come from a finite lexicon. -/
def split (z : String) : String × Count :=
  match z.data.reverse.drop "paśyati".data.length with
  | 'n' :: 'n' :: 'ā' :: xs => (String.mk xs.reverse,.pl)
  | 'n' :: 'ā' :: xs => (String.mk xs.reverse,.pl)
  | 'u' :: 'a' :: xs => (String.mk xs.reverse,.du)
  | xs => (String.mk (xs.drop 2).reverse,.sg)

theorem inverse {b z : String} {n : Count} (h : z ∈ run b n) : split z = (b,n) := by
  rw [run_eq] at h
  cases n <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  · rcases h with rfl | rfl <;>
      rw [split,String.data_append,List.reverse_append] <;>
      change (String.mk b.data.reverse.reverse,Count.sg) = (b,.sg) <;>
      rw [List.reverse_reverse]
  · subst z
    rw [split,String.data_append,List.reverse_append]
    change (String.mk b.data.reverse.reverse,Count.du) = (b,.du)
    rw [List.reverse_reverse]
  · rcases h with rfl | rfl <;>
      rw [split,String.data_append,List.reverse_append] <;>
      change (String.mk b.data.reverse.reverse,Count.pl) = (b,.pl) <;>
      rw [List.reverse_reverse]

def read (z : String) : Option (String × Count) :=
  let (b,n) := split z
  if (run b n).contains z then some (b,n) else none

theorem reader (z b : String) (n : Count) :
    read z = some (b,n) ↔ z ∈ run b n := by
  constructor
  · unfold read
    obtain ⟨j,c⟩ := split z
    simp only [List.contains_iff_mem,Option.ite_none_right_eq_some,Option.some.injEq,
      Prod.mk.injEq]
    rintro ⟨h,rfl,rfl⟩
    exact h
  · intro h
    simp only [read,inverse h,List.contains_iff_mem,h,if_true]

theorem unique {b c z : String} {m n : Count}
    (h : z ∈ run b m) (k : z ∈ run c n) : b = c ∧ m = n :=
  Prod.mk.inj ((inverse h).symm.trans (inverse k))

theorem bySchool_subset (s : Doubling) (b : String) (n : Count) (z : String)
    (h : z ∈ bySchool s b n) : z ∈ run b n := by
  rw [bySchool_eq] at h
  rw [run_eq]
  cases n with
  | pl =>
    dsimp only at h ⊢
    split at h
    · exact h
    · simp only [List.mem_singleton] at h
      exact List.mem_cons.mpr (.inl h)
  | _ => exact h

theorem understood (s : Doubling) (b : String) (n : Count) (z : String)
    (h : Reading s b n z) : read z = some (b,n) :=
  (reader ..).mpr (bySchool_subset s b n z ((bySchool_iff ..).mpr h))

example : run "avatār" .sg = ["avatāraṃpaśyati","avatārampaśyati"] := rfl
example : run "avatār" .du = ["avatāraupaśyati"] := rfl
example : run "avatār" .pl = ["avatārānpaśyati","avatārānnpaśyati"] := rfl
example : bySchool .teachers "avatār" .pl = ["avatārānpaśyati"] := rfl
example : bySchool .sakalya "avatār" .pl = ["avatārānpaśyati"] := rfl
example : read "avatārānnpaśyati" = some ("avatār",.pl) := rfl
example : read "avatārammpaśyati" = none := rfl
example : read "avatārāṇpaśyati" = none := rfl
example : read "avatārāṃpaśyati" = none := rfl
example : contact .unrestricted .du "avatāram" = [] := rfl

end Panini.Whole.FordNumberEdge
