import Panini.Whole.VipsaEvidence
import Panini.Whole.DualVowel
import Panini.Whole.KharGrammar
import Panini.Certified.PronounChanges
import Panini.Certified.SibilantLimits

/-!
# Why two adjacent kān do not suffice for 8.3.12

Kāśikā on 8.3.12 cites kāṃskān bhojayati, contrasting kān kān paśyati.
Nyāsa explains the latter as one question and one disparagement. In
the former it derives the accusative plural of kim, then vīpsā, ru,
visarga and s. We follow this ru reading, excluding the alternative
direct s analysis. The Nyāsa's two earlier references are identified by
wording (prathamayoḥ pūrvasavarṇaḥ and tasmāc chaso naḥ puṃsi), here
6.1.102–103. At 8.3.48 Kāśikā lists precisely this repetition and
Nyāsa explains priority over 8.3.37.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.48.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.103.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.4.htm

One analysed accusative question about a finite set of referents.
For distribution the same predication must cover all of them. The
other reading supplies a separate pejorative kān agreeing with the
question, without attempting a semantics of contempt. Only the first
junction in ordinary saṃhitā is treated. No accents, later recitation
options or following verb. A combining tilde marks the second nasal
possibility predicted by 8.3.2 alongside the written anusvāra example.
Spaces are omitted throughout. This is neither the chav window of
EarlyRu nor the kinship compound of ChildTone.
-/

namespace Panini.Whole.SibilantTwin
open Batch Certified SibilantLimits
open Repetition (Form Occurrence)
open Sandhi (basic aa)

inductive Meaning where
  | distribute (key : Vipsa.Key)
  | censure

structure Input where
  scene : Vipsa.Scene
  meaning : Meaning
  use : PronounChanges.Use := .principal
  gender : VowelJunctions.Gender := .masculine
  joined : Bool := true

def size (x : Input) := (Unknown.unique x.scene.targets).length

def Suitable (x : Input) :=
  3 ≤ size x ∧ x.use = .principal ∧ x.gender = .masculine

def Evidence (x : Vipsa.Scene) : Meaning → Prop
  | .distribute k => Vipsa.Covers x k
  | .censure => True

def Domain (x : Input) :=
  Suitable x ∧ x.joined = true ∧ Evidence x.scene x.meaning

/-! The actual short-a proposal feeds pūrvasavarṇa. Strip the ś of
śas using the existing ending interface. Its s is still available. -/

def ending := DualVowel.Ending.shas

def trial (u : PronounChanges.Use) : PronounChanges.MemberQuery :=
  ⟨[],⟨"kim",u,['k','i'],'m'⟩,
    {kind := .sup ending.cas ending.num, sounds := ending.exposed.filterMap Sandhi.Letter.base},
    ['k','a']⟩

def seam (u : PronounChanges.Use) : VowelJunctions.CaseSite :=
  let left := if (trial u).result.getLast? == some 'a' then basic .a else .accessory
  ⟨ending.form,⟨left,ending.exposed.headD .accessory,true,[aa]⟩,false⟩

def finalSite (x : Input) : VowelJunctions.FinalS :=
  let q := seam x.use
  ⟨q,.purva,x.gender,ending.exposed.tail,q.w.out ++ [basic .n]⟩

def admitted (x : Input) :=
  Nominal.acceptsNumber ending.cas (size x) ending.num &&
  PronounChanges.kimRule "ka" (trial x.use) &&
  VowelJunctions.contraction (seam x.use) &&
  VowelJunctions.changeS (finalSite x)

theorem ka (u : PronounChanges.Use) :
    PronounChanges.kimRule "ka" (trial u) = true ↔ u = .principal := by
  rw [PronounChanges.exactKa.iff_spec]
  exact ⟨fun h => h.1.2.1,fun h =>
    ⟨⟨rfl,h,.inl ⟨.acc,.pl,rfl⟩⟩,by cases u <;> decide,
      by change ¬ ∃ r, [Sound.a,.s] = .t :: r ∨ [Sound.a,.s] = .h :: r
         simp,rfl⟩⟩

theorem contracted (u : PronounChanges.Use) :
    VowelJunctions.contraction (seam u) = true := by
  apply (VowelJunctions.exactDirect.iff_spec _).mpr
  exact ⟨⟨rfl,.inr (.inr (.inr rfl)),.head _,.inl (.head _)⟩,
    aa,.inl ⟨rfl,rfl⟩,rfl⟩

theorem final_iff (x : Input) :
    VowelJunctions.changeS (finalSite x) = true ↔ x.gender = .masculine := by
  rw [VowelJunctions.exactFinalN.iff_spec]
  have h := ((VowelJunctions.exactDirect.iff_spec _).mp (contracted x.use)).1
  exact ⟨fun e => e.2.2.2.1, fun g =>
    ⟨rfl,h,rfl,g,rfl,aa,.inl ⟨rfl,rfl⟩,rfl,rfl⟩⟩

-- connects: Panini.Certified.PronounChanges | Panini.Certified.VowelJunctions | admitted_iff | The short a of ka and exposed śas supply the particular long merger needed to replace the remaining s by n.
theorem admitted_iff (x : Input) : admitted x = true ↔ Suitable x := by
  simp only [admitted,Bool.and_eq_true,Nominal.number_iff,ka,contracted,final_iff,
    and_true,and_assoc]
  rfl

def inflected (x : Input) : Form :=
  let phones := (finalSite x).result.filterMap fun l => match l with
    | .ordinary p => some p
    | _ => none
  { key := "kim", front := [String.mk (trial x.use).result.dropLast],
    ending := [Ru.spell phones] }

def kan : Form := {key := "kim",front := ["k"],ending := ["ān"]}

theorem supplied (x : Input) : inflected x = kan := by rfl

def copy : Meaning → Bool
  | .distribute _ => true
  | .censure => false

def pair (b : Bool) : List Occurrence := [⟨kan,false⟩,⟨kan,b⟩]

def combine (s : Vipsa.Scene) (f : Form) : Meaning → Option (List Occurrence)
  | .distribute k =>
      let p := Echo.pair f
      if Vipsa.accepts s k f [] p then some p.occurrences else none
  | .censure => some [⟨f,false⟩,⟨{kan with key := "kim (kutsā)"},false⟩]

def expectedPair : Meaning → List Occurrence
  | .distribute _ => pair true
  | .censure => [⟨kan,false⟩,⟨{kan with key := "kim (kutsā)"},false⟩]

def prepare (x : Input) :=
  if admitted x && x.joined then combine x.scene (inflected x) x.meaning else none

theorem combine_iff (s : Vipsa.Scene) (m : Meaning) (p : List Occurrence) :
    combine s kan m = some p ↔ Evidence s m ∧ p = expectedPair m := by
  cases m with
  | censure => simp [combine,Evidence,expectedPair,eq_comm]
  | distribute k =>
    have mark : Vipsa.accepts s k kan [] (Echo.pair kan) = true ↔ Vipsa.Covers s k :=
      (Vipsa.accepted ..).trans (and_iff_left rfl)
    by_cases h : Vipsa.Covers s k
    · simp only [combine,mark,h,if_true,Option.some.injEq,Evidence,true_and]
      exact eq_comm
    · simp [combine,mark,h,Evidence]

-- connects: Panini.Whole.Attachment | Panini.Whole.VipsaEvidence | prepared_iff | The same targets determine the plural column and the extent one predicate must cover to generate a marked second occurrence.
theorem prepared_iff (x : Input) (p : List Occurrence) :
    prepare x = some p ↔ Domain x ∧ p = expectedPair x.meaning := by
  unfold prepare
  rw [supplied]
  split
  next h =>
    rw [Bool.and_eq_true,admitted_iff] at h
    simp [combine_iff,Domain,h.1,h.2]
  next h =>
    rw [Bool.and_eq_true,admitted_iff] at h
    exact iff_of_false (by simp) (fun k => h ⟨k.1.1,k.1.2.1⟩)

/-! Extract the word keys and copy link from the two occurrences.
The restricted transcriptions are evaluated only on the generated pair. -/

def word (o : Occurrence) := String.join (o.expression.front ++ o.expression.ending)

def boundary (l r : Occurrence) : Border :=
  {key := word l, nextKey := word r,
   last := if (word l).data.getLast? == some 'n' then .n else .s,
   previous := if (word l).data.dropLast.getLast? == some 'ā' then .plain .aa else .other,
   next := if (word r).data.head? == some 'k' then Sibilants.lit .k else .other,
   following := if (word r).data[1]? == some 'ā' then some (.plain .aa) else none,
   copyOf := if r.amredita then some 0 else none}

def site (b : Bool) : Border :=
  {key := "kān",nextKey := "kān",previous := .plain .aa,next := Sibilants.lit .k,
   following := some (.plain .aa),copyOf := if b then some 0 else none}

theorem linked (b : Bool) : repeated (site b) = true ↔ b = true := by
  rw [exactRepeated.iff_spec]
  simp [RepeatedSpec,AtEdge,site]

def nasal (q : Border) (v : Bool) :=
  let n : Nasal := {border := q,out := (q.previous,v)}
  if v then nasalChoice n else insertSign ⟨n,[q.previous,.anusvara]⟩

theorem nasal_options (v : Bool) : nasal (site true) v = true := by
  have h := (exactRepeated.iff_spec _).mp ((linked true).mpr rfl)
  have src : SourceSpec (site true) :=
    ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))⟩
  have free : ¬ ForceSpec (site true) := by
    intro f
    have a := f.2
    rw [← at_iff] at a
    exact (by decide : aT (site true).next ≠ true) a
  cases v <;> simp [nasal,exactNasalChoice.iff_spec,exactSign.iff_spec,InsertSignSpec,
    NasalChoiceSpec,src,free]

def body (q : Border) (v : Bool) :=
  q.key.data.dropLast ++ [if v then '̃' else 'ṃ']

def window (q : Border) : Khar.Window :=
  ⟨match q.next with | .plain p => p | _ => .p .h,
    q.following.bind fun l => match l with | .plain p => some p | _ => none⟩

def breath (q : Border) (v : Bool) :=
  let s := body q v
  let last := match q.out with | .ru => B191.Phone.ru | _ => B191.na
  Pause.visargaRun ⟨s,last,Ru.atSite (some (window q).right),s ++ ['ḥ']⟩

theorem breath_ok (v : Bool) : breath (site true) v = true := by
  apply (Pause.exactVisarga.iff_spec _).mpr
  exact ⟨.inr rfl,.inr (.inl ⟨.unvoiced .velar false,rfl,.inl ⟨_,_,rfl⟩⟩),rfl⟩

/-- One lexical entry at junction 1 of formation 0. A distinct
pejorative after the interrogative cannot instantiate this entry. -/
def records (q : Border) : List Sibilants.GanaRecord :=
  if q.key == "kān" && q.nextKey == "kān" && q.copyOf == some q.self
  then [⟨"kaskādi",0,1⟩] else []

def lexical (q : Border) (v : Bool) (rs : List Sibilants.GanaRecord) :=
  let c := Khar.contact (window q) .dental
  Sibilants.kaska ⟨{c with before := if v then [q.previous] else [q.previous,.anusvara]},rs,0,1⟩

def choose (q : Border) (v : Bool) (rs : List Sibilants.GanaRecord) :=
  if lexical q v rs then [Khar.realize (window q).right .dental]
  else (Khar.grammar Khar.tie).outputs (window q)

theorem lexical_iff (v : Bool) (rs : List Sibilants.GanaRecord) :
    lexical (site true) v rs = true ↔ ⟨"kaskādi",0,1⟩ ∈ rs := by
  let c := {Khar.contact (window (site true)) .dental with
    before := if v then [(site true).previous] else [(site true).previous,.anusvara]}
  have a : Sibilants.AfterH c := ⟨⟨rfl,rfl,rfl⟩,.inl (.inl rfl)⟩
  have n : ¬ Sibilants.InBefore c := by
    rw [← Sibilants.before_in]
    cases v <;> decide
  have e : Sibilants.Output c (Sibilants.lit .s) := rfl
  change Sibilants.kaska ⟨c,rs,0,1⟩ = true ↔ _
  rw [Sibilants.exactKaska.iff_spec,Sibilants.KaskaSpec,← Sibilants.record_iff]
  simp only [a,n,e,not_false_eq_true,and_self,false_and,false_or,true_and,
    List.contains_iff_mem,and_true]

-- connects: Panini.Certified.Sibilants | Panini.Whole.KharGrammar | priority | Erasing the attested lexical record would select both ordinary breath options at this same k plus ā instead of s.
theorem priority (v : Bool) :
    choose (site true) v (records (site true)) = ['s'] ∧
    choose (site true) v [] = ['ḥ','ẖ'] := by
  have h : lexical (site true) v (records (site true)) = true :=
    (lexical_iff ..).mpr (.head _)
  have z : lexical (site true) v [] ≠ true := by simp [lexical_iff]
  unfold choose
  rw [if_pos h,if_neg z,Khar.writes]
  exact ⟨rfl,rfl⟩

inductive Path where
  | nasalized | sign | separate
  deriving DecidableEq

def output (q : Border) (v : Bool) : List (Path × String) :=
  if nasal q v && breath q v then
    (choose q v (records q)).map fun c =>
      (if v then .nasalized else .sign, String.mk (body q v ++ c :: q.nextKey.data))
  else []

def join (q : Border) : List (Path × String) :=
  if repeated q then output q true ++ output q false
  else [(.separate,q.key ++ q.nextKey)]

def finish : List Occurrence → List (Path × String)
  | [l,r] => join (boundary l r)
  | _ => []

def results : Bool → List (Path × String)
  | true => [(.nasalized,"kā̃skān"),(.sign,"kāṃskān")]
  | false => [(.separate,"kānkān")]

-- connects: Panini.Certified.SibilantLimits | Panini.Certified.Pause | continues | Only the actual copy lets final n reach the two nasal treatments and visarga before k.
theorem continues (m : Meaning) :
    finish (expectedPair m) = results (copy m) := by
  have b : finish (expectedPair m) = join (site (copy m)) := by cases m <;> rfl
  rw [b]
  cases copy m
  · rw [join,if_neg (by simp [linked])]
    rfl
  · rw [join,if_pos ((linked true).mpr rfl)]
    simp only [output,nasal_options,breath_ok,Bool.and_self,if_true,
      (priority true).1,(priority false).1]
    rfl

def run (x : Input) := (prepare x).toList.flatMap finish

/-- Relate the history and the sounds directly to the two analyses. -/
def Reading (x : Input) (t : Path) (w : String) :=
  Domain x ∧
  match x.meaning with
  | .distribute _ =>
      (t = .nasalized ∧ w = "kā̃skān") ∨ (t = .sign ∧ w = "kāṃskān")
  | .censure => t = .separate ∧ w = "kānkān"

-- connects: Panini.Whole.VipsaEvidence | Panini.Certified.SibilantLimits | sound_complete | A predication covering the referents makes the second kān a copy and activates the previously absent ru route.
theorem sound_complete (x : Input) (t : Path) (w : String) :
    (t,w) ∈ run x ↔ Reading x t w := by
  simp only [run,List.mem_flatMap,Option.mem_toList,Option.mem_def,prepared_iff]
  constructor
  · rintro ⟨p,⟨d,rfl⟩,h⟩
    rw [continues] at h
    refine ⟨d,?_⟩
    cases e : x.meaning <;> simp [e,results,copy] at h ⊢ <;> exact h
  · rintro ⟨d,h⟩
    refine ⟨_,⟨d,rfl⟩,?_⟩
    rw [continues]
    cases e : x.meaning <;> simp [e,results,copy] at h ⊢ <;> exact h

theorem progress (x : Input) : Domain x ↔ ∃ t w, Reading x t w := by
  constructor
  · intro d
    cases e : x.meaning with
    | distribute k => exact ⟨.sign,"kāṃskān",d,by simp [e]⟩
    | censure => exact ⟨.separate,"kānkān",d,by simp [e]⟩
  · rintro ⟨_,_,h,_⟩
    exact h

def grammar : Pass Input Path String where
  accepts := Domain
  allows := Reading
  run := run
  checked := sound_complete
  progress := progress

/-- Recover the single covering predication from the audible junction,
even after forgetting which spelling path was taken. -/
theorem recovery (x : Input) :
    "kāṃskān" ∈ grammar.outputs x ↔ Suitable x ∧ x.joined = true ∧
      ∃ k, x.meaning = .distribute k ∧ Vipsa.Covers x.scene k := by
  rw [Pass.realizes]
  change (∃ t, Reading x t "kāṃskān") ↔ _
  cases e : x.meaning <;> simp [Reading,Domain,Evidence,e]

/-- Finite coverage and duplicate elimination recur on the supplied
lists. All remaining stages are fixed and the sole fork is binary. -/
theorem bound (x : Input) : (run x).length ≤ 2 := by
  unfold run
  cases h : prepare x with
  | none => simp
  | some p =>
    rw [((prepared_iff ..).mp h).2,Option.toList_some,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,continues]
    cases copy x.meaning <;> decide

def feed : Vipsa.Key := ⟨7,.action,"bhojayati"⟩
def sample : Input :=
  {scene := ⟨[0,1,2],[(feed,0),(feed,1),(feed,2)]⟩,meaning := .distribute feed}

theorem contrast :
    grammar.outputs sample = ["kā̃skān","kāṃskān"] ∧
    grammar.outputs {sample with meaning := .censure} = ["kānkān"] := by decide

theorem controls :
    VowelJunctions.changeS {(finalSite sample) with history := .homogeneous} = false ∧
    run {sample with scene := ⟨[0,1,1],[(feed,0),(feed,1)]⟩} = [] ∧
    run {sample with scene := ⟨[0,1,2],[(feed,0),(feed,1),({feed with id := 8},2)]⟩} = [] ∧
    run {sample with gender := .feminine} = [] ∧
    run {sample with use := .name} = [] ∧
    run {sample with joined := false} = [] ∧
    "kāṃḥkān" ∉ grammar.outputs sample ∧
    "kāṃskān" ∉ grammar.outputs {sample with meaning := .censure} := by decide

end Panini.Whole.SibilantTwin
