import Panini.Whole.FirstTone
import Panini.Whole.SuffixPitch
import Panini.Certified.CaseCompounds
import Panini.Certified.Quantity

/-!
# Why the high vowel of kumāra can move from the third to the first

Two positive nominative singulars on the joined branch. The first
denotes a young person. The lexical analysis follows the Nyāsa's
pacādi ac at 6.2.26. We assume the root analysis, the surface segment
kumār before ac, ordinary internal suP loss, and the restored kumāra
form of feminine kumārī in the relevant compounds. The genders are
those *before* that restoration. No feminine derivation is attempted.

* The Kāśikā's 2.1.67 applies to yuvan. Its four age predicates cannot
  be used to obtain the kumāra construction.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.66.htm
* The Kāśikā's 2.1.70 gives kumārī + śramaṇā and two sets of partners.
  We take heads in their cited gender only, omitting the additional
  feminine variants of the eight masculine citations.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.69.htm
* For the separate example kumāra-pratyenāḥ of 6.2.27, use the
  qualifying reading of 2.1.57 with the Nyāsa's mutual restriction,
  through FirstTone. The citation supports the outer compound. The
  two analyses of the inner pratyenas are outside this interface.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.56.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.42.htm
* The c-marked exponent gives the last vowel of kumāra its high.
  The broad reading of 6.2.26 preserves that high in a karmadhāraya,
  displacing the last vowel of the whole. The Nyāsa at 6.2.27 moves
  that same high to the initial vowel before pratyenas.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.163.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.223.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.26.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.27.htm

Keys and vowel counts use the same normalized phones. Output is the
primary tier before vowel contact, external inflection and dependent
svarita. It includes neither final lengthening in pratyenāḥ nor any
pūga name, free phrase, genitive analysis or rival lexical accent rule.
Denotations, senses, comparison sets and the citation record are supplied.
-/

namespace Panini.Whole.YoungTone

open Certified Batch Grammar.Phonemes
open CaseCompounds (Gender)
open FirstAccent (Contour high)

section Lexicon
open Sound
local instance : Coe Sound B163.Phone := ⟨B163.Phone.listed⟩

def kumara : B163.Stem := [k,u,m,.aa,r,a]
def ac := SuffixPitch.release "ac".toList

def lexical : AccentBases.Form :=
  {base := slp kumara.dropLast, ending := String.mk ac.body, markers := ac.marks}

theorem analysis :
    SuffixPitch.Marked "ac".toList ac ∧ lexical.base ++ lexical.ending = slp kumara := by
  simp only [SuffixPitch.Marked,← RemainingVoices.exactCutu.iff_spec,
    ← ItMarkers.exactFinal.iff_spec,← ItMarkers.exactDeletion.iff_spec]
  decide

-- connects: Panini.Whole.SuffixPitch | Panini.Certified.AccentBases | lexical_iff | The exposed a of ac counts as the last vowel while the removed c is still visible to the accent rule.
theorem lexical_iff (z : B132.Pattern) :
    AccentBases.cit ⟨lexical,z⟩ = true ↔ z = [.low,.low,.udatta] := by
  rw [AccentBases.exactCit.iff_spec]
  have hc : 'c' ∈ ac.marks := by decide
  change ('c' ∈ ac.marks ∧ false = false ∧ 2 < 3 ∧ z = [.low,.low,.udatta]) ↔ _
  simp [hc]

def decodeTone : B132.Tone → Option B134.Pitch
  | .low => none | .udatta => high | .svarita => some .svarita

def original : Contour :=
  let z := B132.acute (AccentBases.size lexical - 1) 0
  if AccentBases.cit ⟨lexical,z⟩ then z.map decodeTone else []

theorem original_eq : original = [none,none,high] := by
  unfold original
  dsimp only
  rw [if_pos ((lexical_iff (B132.acute (AccentBases.size lexical - 1) 0)).mpr rfl)]
  rfl

end Lexicon

structure Facts where
  unitId : Nat
  ref : Nat
  ground : Nat
  gender : Gender
  possible : List Nat := []

structure Input where
  young : Facts
  partner : Facts
  stem : B163.Stem
  usage : List AttributeUsage.Citation := []

def Input.key (x : Input) := Integration.Nasal.spell x.stem
def Input.width (x : Input) := B132.nuclei (slp x.stem)

def Facts.nom (a : Facts) (key : String) : CaseCompounds.Member :=
  {key, unitId := a.unitId, vibhakti := .nom, object := a.ref,
   ground := a.ground, gender := a.gender}

def pair (x : Input) : CaseCompounds.Query :=
  {left := x.young.nom (Integration.Nasal.spell kumara),
   right := x.partner.nom x.key, result := .tatpurusa .left .right}

private theorem slots (p : CaseCompounds.Slot → Prop) :
    (∃ k, p k) ↔ p .left ∨ p .right := by
  constructor
  · rintro ⟨k,h⟩
    cases k <;> simp [h]
  · exact fun h => h.elim (fun t => ⟨.left,t⟩) (fun t => ⟨.right,t⟩)

theorem no_yuvan (x : Input) : CaseCompounds.run .shared CaseCompounds.youthful (pair x) ≠ true := by
  rw [Ne,CaseCompounds.exactYouthful.iff_spec]
  simp [CaseCompounds.Licenses,slots,CaseCompounds.Query.get,CaseCompounds.Youthful,
    CaseCompounds.Named,pair,Facts.nom,show Integration.Nasal.spell kumara = "kumāra" by rfl]

def Listed (x : Input) :=
  x.young.unitId = x.partner.unitId ∧ x.young.ref = x.partner.ref ∧
  x.young.ground ≠ x.partner.ground ∧ x.young.gender = x.partner.gender ∧
  ((x.key ∈ CaseCompounds.feminineOnlyHeads ∧ x.young.gender = .feminine) ∨
   (x.key ∈ CaseCompounds.bothGenderHeads ∧ x.young.gender = .masculine))

def listed (x : Input) :=
  CaseCompounds.run .shared CaseCompounds.junior (pair x) &&
    (x.young.gender != .feminine || CaseCompounds.feminineOnlyHeads.contains x.key)

theorem listed_iff (x : Input) : listed x = true ↔ Listed x := by
  rw [listed,Bool.and_eq_true,CaseCompounds.exactJunior.iff_spec]
  have named (ks : List String) :
      (∃ k ∈ ks, CaseCompounds.Named (x.partner.nom x.key) k) ↔ x.key ∈ ks := by
    simp [CaseCompounds.Named,Facts.nom]
  simp only [CaseCompounds.Licenses,slots,pair,CaseCompounds.Query.get,
    CaseCompounds.Junior,named]
  cases h : x.young.gender <;>
    simp [Listed,CaseCompounds.InFrame,CaseCompounds.Named,Facts.nom,h,
      show Integration.Nasal.spell kumara = "kumāra" by rfl,
      eq_comm (a := x.partner.ref),and_assoc,or_and_right]
  all_goals grind

/-- The right pitch is immaterial to 6.1.223 in this environment.
Its low projection records the head's vowel inventory only. -/
def supports (x : Input) : FirstTone.Input :=
  {a := {id := 1, stem := kumara, sup := 0, tones := original,
         unitId := x.young.unitId, ref := x.young.ref, ground := x.young.ground,
         sense := "young", possible := x.young.possible}
   b := {id := 2, stem := x.stem, sup := 0, tones := List.replicate x.width none,
         unitId := x.partner.unitId, ref := x.partner.ref, ground := x.partner.ground,
         sense := "visited by evil", possible := x.partner.possible}
   citations := x.usage}

def witness : AttributeUsage.Citation :=
  [[("kumāra","young"),("pratyenas","visited by evil")]]

def Qualified (x : Input) :=
  x.key = "pratyenas" ∧ x.young.gender = .masculine ∧ x.partner.gender = .masculine ∧
  AttributeUsage.Linked (supports x).a.reading (supports x).b.reading ∧ witness ∈ x.usage

def qualified (x : Input) :=
  x.key == "pratyenas" && x.young.gender == .masculine &&
    x.partner.gender == .masculine && FirstTone.join (supports x) .modifier

theorem qualified_iff (x : Input) : qualified x = true ↔ Qualified x := by
  have k : (supports x).a.reading.key = ("kumāra","young") := rfl
  have l : (supports x).b.reading.key = (x.key,"visited by evil") := rfl
  have c : (supports x).citations = x.usage := rfl
  have s : B018.caseAt (supports x).a.sup = 0 := by change B018.caseAt 0 = 0; decide
  have t : B018.caseAt (supports x).b.sup = 0 := by change B018.caseAt 0 = 0; decide
  by_cases h : x.key = "pratyenas" <;>
    simp [qualified,Qualified,h,FirstTone.join_iff,FirstTone.Formation,k,l,c,s,t,
      AttributeUsage.Warrant,AttributeUsage.Fixed,AttributeUsage.Free,
      AttributeUsage.lotus,witness,and_assoc]

def Joined (x : Input) := Listed x ∨ Qualified x

theorem shared {x : Input} (h : Joined x) : x.young.ref = x.partner.ref := by
  rcases h with l | q
  · exact l.2.1
  · obtain ⟨_,e,f,_⟩ := q.2.2.2.1.2.2.1
    exact e.trans f.symm

theorem other_key {x : Input} (h : Listed x) : x.key ≠ "pratyenas" := by
  intro e
  rcases h.2.2.2.2 with ⟨k,_⟩|⟨k,_⟩ <;> rw [e] at k <;> revert k <;> decide

def group (x : Input) : Quantity.Group :=
  ⟨if listed x || qualified x then some .tatpurusa else none,
    x.young.ref,x.partner.ref,[]⟩

-- connects: Panini.Certified.CaseCompounds | Panini.Whole.FirstTone | class_iff | The gendered list and an attested modifier furnish two different sources of the same co-referential class.
-- connects: Panini.Certified.CaseCompounds | Panini.Certified.Quantity | class_iff | Classify the two original referents only after the ordered tatpuruṣa is licensed.
theorem class_iff (x : Input) : Quantity.karmadharaya (group x) = true ↔ Joined x := by
  rw [Quantity.exactKarmadharaya.iff_spec]
  have yes : (listed x || qualified x) = true ↔ Joined x := by
    rw [Bool.or_eq_true,listed_iff,qualified_iff,Joined]
  by_cases h : Joined x
  · simp [Quantity.coreferential,Quantity.Group.members,group,yes,h,shared h]
  · simp [Quantity.coreferential,group,yes,h]

def query (x : Input) (z : Contour) : FirstAccent.Query :=
  ⟨{first := (supports x).a.key, second := (supports x).b.key,
    kind := if Quantity.karmadharaya (group x) then .apposition else .other},
   original,x.width,z⟩

def keep (x : Input) (z : Contour) := FirstAccent.run FirstAccent.youth .retain (query x z)
def move (x : Input) (z : Contour) := FirstAccent.run FirstAccent.pratyenas .initial (query x z)
def third (x : Input) := original ++ List.replicate x.width none
def first (x : Input) := high :: List.replicate (original.length + x.width - 1) none

theorem keep_iff (x : Input) (z : Contour) :
    keep x z = true ↔ Joined x ∧ z = third x := by
  have a : (supports x).a.key = "kumāra" := rfl
  by_cases h : Joined x <;>
    simp [keep,FirstAccent.exactYouth.iff_spec,FirstAccent.Youth,query,class_iff,h,a,
      FirstAccent.Karm,FirstAccent.Event,FirstAccent.Realizes,FirstAccent.Preserved,
      FirstAccent.low_iff,third,original_eq,high]

-- connects: Panini.Certified.Quantity | Panini.Certified.FirstAccent | move_iff | The only eligible pair that can move the third-vowel accent has the independently warranted pratyenas reading.
theorem move_iff (x : Input) (z : Contour) :
    move x z = true ↔ Qualified x ∧ z = first x := by
  have a : (supports x).a.key = "kumāra" := rfl
  have b : (supports x).b.key = x.key := rfl
  have eq : Joined x ∧ x.key = "pratyenas" ↔ Qualified x := by
    constructor
    · rintro ⟨l|q,k⟩
      · exact (other_key l k).elim
      · exact q
    · exact fun q => ⟨.inr q,q.1⟩
  rw [← eq]
  by_cases h : Joined x <;>
    simp [move,FirstAccent.exactPratyenas.iff_spec,FirstAccent.Pratyenas,
      query,class_iff,h,a,b,FirstAccent.Karm,FirstAccent.Event,FirstAccent.Realizes,
      FirstAccent.AtStart,FirstAccent.low_iff,first,original_eq,high]

theorem ready (x : Input) (h : 0 < x.width) : FirstTone.Ready (supports x) := by
  constructor
  · simp only [FirstTone.Aligned,FirstTone.Member.count,supports,original_eq]
    decide
  · change 0 < x.width ∧ (List.replicate x.width (none : Option B134.Pitch)).length =
      x.width ∧ ((List.replicate x.width (none : Option B134.Pitch)).filter Option.isSome).length ≤ 1
    simp [h,List.filter_replicate]

def prior (x : Input) :=
  decide (0 < x.width) &&
    AccentRemainders.compound (FirstTone.general (supports x) (FirstTone.normal (supports x)))

theorem prior_iff (x : Input) : prior x = true ↔ 0 < x.width := by
  rw [prior,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  rw [FirstTone.general_iff _ (ready x h), FirstTone.last_iff _ (ready x h)]

inductive Site where | retained | shifted
  deriving DecidableEq

def Domain (x : Input) := 0 < x.width ∧ Joined x

def Allows (x : Input) (s : Site) (z : Contour) :=
  0 < x.width ∧ match s with
  | .retained => Listed x ∧ FirstAccent.Preserved [none,none,high] x.width z
  | .shifted => Qualified x ∧ FirstAccent.AtStart [none,none,high] x.width z

def run (x : Input) : List (Site × Contour) :=
  if prior x && keep x (third x) then
    if move x (first x) then [(.shifted,first x)] else [(.retained,third x)]
  else []

-- connects: Panini.Whole.FirstTone | Panini.Certified.FirstAccent | exact_run | The general compound peak gives way to retention and then, only with a qualified pratyenas, obligatory relocation.
-- connects: Panini.Certified.AccentBases | Panini.Certified.CaseCompounds | exact_run | The high derived from ac survives on the third vowel for exactly the cited-gender śramaṇādi branch.
theorem exact_run (x : Input) (s : Site) (z : Contour) :
    (s,z) ∈ run x ↔ Allows x s z := by
  have dis : Listed x → ¬ Qualified x := fun l q => other_key l q.1
  by_cases h : Listed x
  · cases s <;> by_cases n : 0 < x.width <;>
      simp [run,prior_iff,keep_iff,move_iff,Joined,Allows,h,dis h,n,
        FirstAccent.Preserved,FirstAccent.low_iff,third,original_eq]
  · cases s <;> by_cases n : 0 < x.width <;> by_cases q : Qualified x <;>
      simp [run,prior_iff,keep_iff,move_iff,Joined,Allows,h,q,n,
        FirstAccent.AtStart,FirstAccent.low_iff,first,original_eq]

theorem progress (x : Input) : Domain x ↔ ∃ s z, Allows x s z := by
  constructor
  · rintro ⟨n,l|q⟩
    · exact ⟨.retained,third x,n,l,by
        simp [FirstAccent.Preserved,FirstAccent.low_iff,third,original_eq]⟩
    · exact ⟨.shifted,first x,n,q,by
        simp [FirstAccent.AtStart,FirstAccent.low_iff,first,original_eq]⟩
  · rintro ⟨s,_,n,h⟩
    cases s with
    | retained => exact ⟨n,.inl h.1⟩
    | shifted => exact ⟨n,.inr h.1⟩

def grammar : Pass Input Site Contour := ⟨Domain,Allows,run,exact_run,progress⟩

/-- The 6.2.26 proposal really succeeds before 6.2.27 excludes it. -/
theorem priority (x : Input) (h : Qualified x) (n : 0 < x.width) :
    keep x (third x) = true ∧ grammar.outputs x = [first x] ∧ third x ∉ grammar.outputs x := by
  have k := (keep_iff x _).mpr ⟨.inr h,rfl⟩
  have m := (move_iff x _).mpr ⟨h,rfl⟩
  have out : grammar.outputs x = [first x] := by
    simp [grammar,Pass.outputs,run,prior_iff,n,k,m]
  exact ⟨k,out,by rw [out]; simp [third,first,original_eq,high]⟩

theorem no_final {x : Input} {s : Site} {z : Contour} (h : (s,z) ∈ run x) :
    AccentRemainders.compound (FirstTone.general (supports x) z) ≠ true := by
  obtain ⟨n,e⟩ := (exact_run ..).mp h
  intro hy
  have f := (FirstTone.general_iff _ (ready x n) _).mp hy
  change FirstAccent.AtEnd original x.width z at f
  rw [original_eq] at f
  cases s with
  | retained => exact FirstAccent.distinct_sites _ _ _ n e.2 f
  | shifted =>
    have p : FirstAccent.Preserved [high,none,none] x.width z := by
      have a : FirstAccent.AtStart [none,none,high] x.width z := e.2
      have width : 3 + x.width - 1 = x.width + 1 + 1 := by omega
      simp only [FirstAccent.AtStart,FirstAccent.low_iff,List.length_cons,List.length_nil,
        width,exists_eq_left] at a
      rw [a]
      simp [FirstAccent.Preserved,FirstAccent.low_iff,List.replicate_succ]
    exact FirstAccent.distinct_sites _ _ _ n p f

/-- At most three contour probes. Each special probe checks at most
two formation grounds. All list scans are structural and acyclic. -/
theorem bounded (x : Input) : (run x).length ≤ 1 := by
  unfold run
  split
  · split <;> simp
  · decide

section Examples
open Sound
local instance : Coe Sound B163.Phone := ⟨B163.Phone.listed⟩

private def nun : Input :=
  {young := ⟨1,3,1,.feminine,[]⟩,partner := ⟨1,3,2,.feminine,[]⟩,
   stem := [«ś»,r,a,m,a,«ṇ»,.aa]}

private def sinner : Input :=
  {young := ⟨1,3,1,.masculine,[3,4]⟩,partner := ⟨1,3,2,.masculine,[3,5]⟩,
   stem := [p,r,a,t,y,e,n,a,s],usage := [witness]}

/-- Same six vowels in number. The Kāśikā's kumāra-śramaṇā and
kumāra-pratyenāḥ differ in which first-member vowel bears the high. -/
theorem contrast :
    run nun = [(.retained,[none,none,high,none,none,none])] ∧
    run sinner = [(.shifted,[high,none,none,none,none,none])] := by decide

/-- The two-vowel head is a prediction from a listed partner. -/
theorem controls :
    run {sinner with stem := [p,a,«ṭ»,u],usage := []} =
      [(.retained,[none,none,high,none,none])] ∧
    run {nun with young.gender := .masculine} = [] ∧
    run {nun with partner.ref := 2} = [] ∧
    run {sinner with usage := []} = [] ∧
    run {sinner with partner.possible := [3]} = [] := by decide

end Examples
end Panini.Whole.YoungTone
