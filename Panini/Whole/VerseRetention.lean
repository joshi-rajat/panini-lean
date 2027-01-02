import Panini.Certified.VedicLoss
import Panini.Certified.PronounScope
import Panini.Certified.WordEndings
import Panini.Whole.NasalPlace
import Panini.Whole.StemQuantity

/-!
# Why the long ā survives in yā kṣetrā and yā vanā

Take a simple lexical short-a stem with a live external case ending.
The case analysis, gender, stage of replacement and aligned witnesses
are given. We follow the short śi reading of the Nyāsa at 6.1.70.
Certified.VedicLoss checks the actual substitute of 7.1.20. Its
ordinary-a comparison convention needs the place of a possible
surviving nasal. We derive it from the stem, then prove that comparison
agrees with a forward realization of each licensed history.

The affix, even after lopa, gives the strong designation. Thus both
paths insert n and lengthen a. The empty residue puts this n at the
end of the pada, where 8.2.7 removes it. On the other path i follows
and the intervening long ā makes 8.4.2 the relevant ṇatva test.
Scan every possible source in this one pada with no independent lexical
exceptions. No singular vocative, compound analysis, special nigama
variant of 6.4.9, later sandhi or accent. We derive the long reading
only. Stems use ordinary segmented sounds and citations use unaccented
IAST. Missing or incompatible evidence supplies no result.

* [Kāśikā and Nyāsa at 6.1.70](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.70.htm)
* [Kāśikā at 7.1.72](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.72.htm)
* [Kāśikā at 6.4.8](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.8.htm)
* [Kāśikā at 8.2.7](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.7.htm)
* [Kāśikā at 8.4.2](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm)
-/

namespace Panini.Whole.VerseRetention

open Batch Certified VedicLoss
open B163 (Phone Stem)
open CountNum (letter)
open ClusterChanges (Cause)

def span (src : Phone) (rest : Stem) : ClusterChanges.Local :=
  ⟨ClusterChanges.propose (letter src) ((rest ++ [Phone.aa]).map letter),0,0⟩

def turns : Stem → Bool
  | [] => false
  | src :: rest => ClusterChanges.separated (span src rest) || turns rest

def Trigger (front : Stem) : Prop :=
  ∃ before src rest, front = before ++ src :: rest ∧ Cause (letter src) ∧
    ∀ ph ∈ rest, ClusterChanges.Pass (letter ph)

private theorem gap_iff (src : Phone) (rest : Stem) :
    ClusterChanges.separated (span src rest) = true ↔
      Cause (letter src) ∧ ∀ ph ∈ rest, ClusterChanges.Pass (letter ph) := by
  rw [ClusterChanges.exactSeparated.iff_spec,ClusterChanges.SeparatedSpec]
  have clear : ClusterChanges.Pass (letter .aa) :=
    (ClusterChanges.through_iff _).mp (by decide)
  have flat (l : List ClusterChanges.Letter) :
      (l.map ClusterChanges.Unit.segment).flatMap ClusterChanges.Unit.spell = l := by
    induction l <;> simp_all [ClusterChanges.Unit.spell]
  simp only [span,ClusterChanges.Path,ClusterChanges.Changes,ClusterChanges.propose,flat]
  simp only [List.forall_mem_map,List.forall_mem_append]
  simp [ClusterChanges.Transparent,ClusterChanges.Unit.spell,clear]

theorem turns_iff (front : Stem) : turns front = true ↔ Trigger front := by
  induction front with
  | nil => simp [turns,Trigger]
  | cons src rest ih =>
    rw [turns,Bool.or_eq_true,gap_iff,ih]
    constructor
    · rintro (⟨h,k⟩ | ⟨before,v,tail,e,h,k⟩)
      · exact ⟨[],src,rest,rfl,h,k⟩
      · exact ⟨src :: before,v,tail,by rw [e]; rfl,h,k⟩
    · rintro ⟨_ | ⟨pfx,before⟩,v,tail,e,h,k⟩
      · simp at e
        exact .inl (by rw [e.1,e.2]; exact ⟨h,k⟩)
      · exact .inr ⟨before,v,tail,(List.cons.inj e).2,h,k⟩

structure Input where
  frame : Window Nominal
  lemma : String
  front : Stem
  cas : B161.Case
  count : B161.Count := .pl
  gender : Declension.Gender := .neuter
  live : B160.Ending := .replace "śi"

def text (x : Input) := (Integration.Nasal.spell x.front).data

def noun (x : Input) : Nominal :=
  ⟨x.lemma,text x ++ ['a'],.other,x.gender,x.cas,x.count⟩

def comparison (x : Input) : NounSpelling :=
  .ordinaryA (if turns x.front then .retroflex else .dental)

def query (x : Input) (w : Word) : Neuter := ⟨x.frame,noun x,x.live,comparison x,w⟩

def choices (x : Input) :=
  plurals (query x ⟨(noun x).stem,B161.source x.cas x.count,['ś','i'],[]⟩)

def Slot (x : Input) :=
  x.frame.register = .vedic ∧ (x.cas = .nom ∨ x.cas = .acc) ∧
    x.count = .pl ∧ x.gender = .neuter ∧ x.live = .replace "śi"

def History (x : Input) (w : Word) :=
  w.stem = text x ++ ['a'] ∧ w.original = B161.source x.cas x.count ∧
    w.affix = ['ś','i'] ∧ (w.residue = [] ∨ w.residue = ['i'])

theorem choices_iff (x : Input) (w : Word) :
    w ∈ choices x ↔ Slot x ∧ History x w ∧
      Cited x.frame (noun x) (nounText (comparison x) w) := by
  rw [← List.contains_iff_mem]
  change plural (query x w) = true ↔ _
  rw [exactShortShi.iff_spec]
  simp [OfShi,Slot,History,upstream,query,noun,Declension.SixClass,and_assoc]

/-! ## The strong designation follows the affix even on the empty branch. -/

def standing (w : Word) :=
  let ending : Indeclinables.Ending := if w.affix == ['ś','i'] then .shi else .other
  PronounScope.endingRule .substitute ⟨.neuter,ending⟩

theorem standing_iff (w : Word) : standing w = true ↔ w.affix = ['ś','i'] := by
  rw [standing,PronounScope.exactShi.iff_spec]
  simp [PronounScope.shiSpec]

def base (x : Input) : Stem := x.front ++ [Phone.listed .a]

def site (x : Input) (w : Word) : NasalPositions.Environ :=
  {sounds := base x, neuter := x.gender == .neuter, position := some .direct,
   ending := if w.residue.isEmpty then [] else [.listed .i], strong := standing w}

def insertions (x : Input) (w : Word) := NasalPositions.strongN (site x w)

theorem insertions_iff (x : Input) (w : Word) (aug : Stem) :
    aug ∈ insertions x w ↔ x.gender = .neuter ∧ w.affix = ['ś','i'] ∧
      aug = x.front ++ [Phone.listed .a,.listed .n] := by
  have num : B163.num (base x) = x.front ++ [Phone.listed .a,.listed .n] :=
    B163.insert_at_last_vowel x.front [] (.listed .a) (.listed .n) (by decide) rfl
  have vowel : (base x).any B163.vowel = true := by
    exact List.any_eq_true.mpr ⟨.listed .a,by simp [base],by decide⟩
  change aug ∈ NasalPositions.strongN (site x w) ↔ _
  refine (CompoundGender.check_iff NasalPositions.strongN ⟨site x w,aug⟩).symm.trans ?_
  rw [NasalPositions.exactStrong.iff_spec]
  simp only [NasalPositions.StrongN,site,standing_iff,← Augments.num_ok,num,vowel]
  simp [base,Phone.base,eq_comm (a := aug)]

def prolonged (x : Input) (aug : Stem) : Stem :=
  x.front ++ Phone.aa :: aug.drop (base x).length

/-- The right side of this site comes from the output of num. -/
def lengthSite (x : Input) (w : Word) (aug : Stem) : StemLength.Nominal :=
  let before := x.front.map StemQuantity.code
  let right := (aug.drop (base x).length).map StemQuantity.code
  ⟨⟨before,'a',right,(prolonged x aug).map StemQuantity.code⟩,if standing w then .shi else .other,true⟩

def stems (x : Input) (w : Word) :=
  (insertions x w).filter fun aug => StemLength.nStrongRun (lengthSite x w aug)

theorem stems_iff (x : Input) (w : Word) (aug : Stem) :
    aug ∈ stems x w ↔ x.gender = .neuter ∧ w.affix = ['ś','i'] ∧
      aug = x.front ++ [Phone.listed .a,.listed .n] := by
  rw [stems,List.mem_filter,insertions_iff,StemLength.exactNStrong.iff_spec]
  refine and_iff_left_of_imp ?_
  rintro ⟨_,hw,rfl⟩
  have drop : (x.front ++ [Phone.listed .a,.listed .n]).drop (base x).length =
      [Phone.listed .n] := by simp [base,List.drop_append]
  simp [StemLength.NStrong,StemLength.Strong,StemLength.Penult,lengthSite,prolonged,
    standing_iff,hw,drop,StemLength.Length,StemQuantity.code,B175.code]

def asPhone : Phone → B126.Phone
  | .listed sym => .p sym
  | .aa => .aa | .ii => .ii | .uu => .uu | .rr => .rr

def edge (w : Word) (long : Stem) : WordEndings.Nominal :=
  let pre := long.dropLast.map asPhone
  {front := pre,last := asPhone (long.getLast?.getD (.listed .a)),
   pada := w.residue.isEmpty, neuter := true, out := pre}

def render (w : Word) (long : Stem) : Form :=
  let before := (Integration.Nasal.spell long.dropLast).data
  if WordEndings.dropN (edge w long) then before
  else before ++ (if turns long.dropLast.dropLast then 'ṇ' else 'n') :: w.residue

def raised (x : Input) := x.front ++ [Phone.aa,.listed .n]

theorem edge_iff (x : Input) (w : Word) :
    WordEndings.dropN (edge w (raised x)) = true ↔ w.residue = [] := by
  rw [WordEndings.exactDropN.iff_spec]
  simp [WordEndings.DropNSpec,WordEndings.FinalN,edge,raised,asPhone]

private theorem withLongA (l : Stem) :
    (Integration.Nasal.spell (l ++ [Phone.aa])).data =
    (Integration.Nasal.spell l).data ++ ['ā'] := by
  simp [Integration.Nasal.spell,String.join,List.foldl_append,Integration.Nasal.iast]

theorem render_eq (x : Input) (w : Word) :
    render w (raised x) =
      text x ++ 'ā' :: (if w.residue = [] then [] else
        (if turns x.front then 'ṇ' else 'n') :: w.residue) := by
  have front : (raised x).dropLast = x.front ++ [Phone.aa] := by simp [raised]
  rw [render]
  simp only [edge_iff,front,withLongA,text]
  split <;> simp

theorem comparison_eq (x : Input) (w : Word) (h : History x w) :
    nounText (comparison x) w = render w (raised x) := by
  rw [render_eq]
  cases ht : turns x.front <;> simp [nounText,comparison,h.1,ht]

def Surface (x : Input) (w : Word) (y : Form) :=
  (w.residue = [] ∧ y = text x ++ ['ā']) ∨
  (w.residue = ['i'] ∧
    ((Trigger x.front ∧ y = text x ++ ['ā','ṇ','i']) ∨
     (¬Trigger x.front ∧ y = text x ++ ['ā','n','i'])))

theorem surface_iff (x : Input) (w : Word) (y : Form) (h : History x w) :
    render w (raised x) = y ↔ Surface x w y := by
  rcases h.2.2.2 with e|e <;> cases ht : turns x.front <;>
    simp [render_eq,Surface,e,← turns_iff,ht,eq_comm (a := y)]

def realize (x : Input) (w : Word) :=
  (stems x w).map fun aug => render w (prolonged x aug)

theorem realize_iff (x : Input) (w : Word) (y : Form) (slot : Slot x) (h : History x w) :
    y ∈ realize x w ↔ render w (raised x) = y := by
  have full : prolonged x (x.front ++ [Phone.listed .a,.listed .n]) = raised x := by
    simp [prolonged,raised,base,List.drop_append]
  simp [realize,stems_iff,slot.2.2.2.1,h.2.2.1,full]

def words (x : Input) : List (Word × Form) :=
  (choices x).flatMap fun w => (realize x w).map (w,·)

def Reading (x : Input) (w : Word) (y : Form) :=
  Slot x ∧ History x w ∧ Surface x w y ∧ Cited x.frame (noun x) y

-- connects: Panini.Certified.VedicLoss | Panini.Certified.PronounScope | words_iff | Recover the strong ending from the identity retained in both witnessed histories.
-- connects: Panini.Certified.PronounScope | Panini.Certified.NasalPositions | words_iff | A silent strong ending still licenses num after the final vowel.
-- connects: Panini.Certified.NasalPositions | Panini.Certified.StemLength | words_iff | The augmented stem supplies the final n for penultimate lengthening.
-- connects: Panini.Certified.VedicLoss | Panini.Certified.WordEndings | words_iff | The residue of śi determines whether the newly inserted n stands at the word edge.
-- connects: Panini.Certified.WordEndings | Panini.Certified.ClusterChanges | words_iff | Only a surviving nasal can undergo ṇatva across the lengthened vowel.
theorem words_iff (x : Input) (w : Word) (y : Form) :
    (w,y) ∈ words x ↔ Reading x w y := by
  constructor
  · intro hw
    obtain ⟨v,hv,hout⟩ := List.mem_flatMap.mp hw
    obtain ⟨z,hz,e⟩ := List.mem_map.mp hout
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨slot,h,cited⟩ := (choices_iff x v).mp hv
    have hr := (realize_iff x v z slot h).mp hz
    rw [comparison_eq x v h,hr] at cited
    exact ⟨slot,h,(surface_iff x v z h).mp hr,cited⟩
  · rintro ⟨slot,h,s,cited⟩
    have hr := (surface_iff x w y h).mpr s
    refine List.mem_flatMap.mpr ⟨w,(choices_iff x w).mpr ⟨slot,h,?_⟩,
      List.mem_map.mpr ⟨y,(realize_iff x w y slot h).mpr hr,rfl⟩⟩
    rwa [comparison_eq x w h,hr]

/-- The surface alone recovers the local decision for a fixed analysed
slot, even if the window admits more than one textual tradition. -/
theorem loss_iff (x : Input) (w : Word) (y : Form) (h : (w,y) ∈ words x) :
    w.residue = [] ↔ y = text x ++ ['ā'] := by
  rcases ((words_iff x w y).mp h).2.2.1 with ⟨e,k⟩ | ⟨e,⟨_,k⟩ | ⟨_,k⟩⟩ <;>
    simp [e,k]

private def fieldInput : Input :=
  {frame := shortField.frame, lemma := "kṣetra", cas := .nom,
   front := [.listed .k,.listed .«ṣ»,.listed .e,.listed .t,.listed .r]}

private def forestInput : Input :=
  {frame := fullForest.frame, lemma := "vana", cas := .acc,
   front := [.listed .v,.listed .a,.listed .n]}

/-- All four separate Kāśikā illustrations use the unaltered citation
tables, with their different neighbours and case analyses. -/
example :
    words fieldInput = [(shortField.proposed,"kṣetrā".data)] ∧
    words {fieldInput with frame := {fieldInput.frame with
      locus := "Kāśikā 6.1.70 c",before := ["yāni"]}} =
      [({shortField.proposed with residue := ['i']},"kṣetrāṇi".data)] ∧
    words forestInput = [(fullForest.proposed,"vanāni".data)] ∧
    words {forestInput with frame := {forestInput.frame with
      locus := "Kāśikā 6.1.70 b",before := ["yā"]}} =
      [(fullForest.proposed.lopa,"vanā".data)] := by decide

/-- A synthetic alignment test with two readings at the same locus. -/
private def paired : Window Nominal :=
  ⟨.vedic,"probe",[],[],[⟨"probe",forest .acc,[],"vanā",[]⟩,
    ⟨"probe",forest .acc,[],"vanāni",[]⟩]⟩

example :
    words {forestInput with frame := paired} =
      [(fullForest.proposed.lopa,"vanā".data),(fullForest.proposed,"vanāni".data)] ∧
    words {forestInput with frame := {paired with register := .ordinary}} = [] ∧
    words {forestInput with frame := {paired with before := ["yā"]}} = [] ∧
    words {forestInput with frame := paired,cas := .nom} = [] ∧
    words {forestInput with live := .replace "śī"} = [] ∧
    words {forestInput with live := .luk} = [] := by decide

end Panini.Whole.VerseRetention
