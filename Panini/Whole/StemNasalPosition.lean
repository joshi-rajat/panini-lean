import Panini.Certified.NasalPositions
import Panini.Certified.PronounScope
import Panini.Certified.Declension
import Panini.Certified.EndingChanges
import Panini.Certified.VedicSubstitutes
import Panini.Certified.Nonfinite
import Panini.Whole.NasalPlace

/-!
# Which nasal or vowel survives?

The stem computations compare proposals on one occurrence. A pair of
licenses for the same insertion does not insert a pair of nasals.
Report intermediate stems before subsequent lengthening, assimilation,
glide formation or deletion. Lexical identity is supplied separately
from sounds. All case slots are live unless stated otherwise.

Follow the Kāśikā readings in Certified.NasalPositions, including the
first account of bahūrj and the ordering of the vowel augment and num
in anaḍuh. See also the examples in Batch.B163 and the special dual
and citation evidence in Certified.VedicSubstitutes.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.48.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.72.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.75.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.82.htm
-/
namespace Panini.Whole.StemNasalPosition

open Batch Certified
open B163 (Stem Phone Form)
open CompoundGender (check)
open Integration.Nasal (spell)
open NasalPositions
local instance : Coe Sound Phone := ⟨Phone.listed⟩

/-!
## Strong endings and the two abhyasta decisions

This pass reports the strong prescriptions, outside special numeral,
pronoun and individual lexical replacements. Weak positions yield no
proposal from this pass. The ordinary suṬ slots are distinguished from
the short śi of the neuter direct plural. For a śatṛ analysis, the
suffix itself supplies the ṛ marker and non-root status. The caller
supplies its already formed stem and the base's abhyasta designation.
The theme and boundary of the long ī rules play no role here.
-/
namespace Strong

structure Input where
  word : Stem
  gender : Declension.Gender
  cas : B161.Case
  count : B161.Count
  origin : Kind := .nonRoot
  marks : List Sound := []
  compound : Bool := false
  bahu : Bool := false
  urj : Bool := false
  satr : Bool := false
  abhyasta : Bool := false

def gender : Declension.Gender → Indeclinables.Gender
  | .masculine => .masculine | .feminine => .feminine | .neuter => .neuter

def row : B161.Case → Indeclinables.NominalCase
  | .nom => .nominative | .acc => .accusative | .ins => .instrumental
  | .dat => .dative | .abl => .ablative | .gen => .genitive | .loc => .locative

def column : B161.Count → Indeclinables.Number
  | .sg => .singular | .du => .dual | .pl => .plural

def shortI (x : Input) :=
  Declension.run (.both .pl) Declension.neuterPlural
    ⟨⟨(spell x.word).data,.other,x.gender⟩,x.cas,x.count,.replace "śi"⟩

def standing (x : Input) :=
  let ending := if shortI x then Indeclinables.Ending.shi
    else .sup ⟨row x.cas,column x.count⟩
  PronounScope.endingRule .substitute ⟨gender x.gender,ending⟩ ||
    PronounScope.endingRule .ordinary ⟨gender x.gender,ending⟩

def NeuterPlural (x : Input) :=
  (x.cas = .nom ∨ x.cas = .acc) ∧ x.count = .pl ∧ x.gender = .neuter

def Strong (x : Input) := NeuterPlural x ∨
  (x.gender ≠ .neuter ∧ (x.cas = .nom ∨ (x.cas = .acc ∧ x.count ≠ .pl)))

theorem short_iff (x : Input) : shortI x = true ↔ NeuterPlural x := by
  simp [shortI,Declension.shortShi.iff_spec,Declension.shortShiSpec,Declension.Slot,
    Declension.SixClass,NeuterPlural,and_assoc]

theorem standing_iff (x : Input) : standing x = true ↔ Strong x := by
  have hn : gender x.gender = .neuter ↔ x.gender = .neuter := by
    cases x.gender <;> decide
  have hm : row x.cas = .nominative ↔ x.cas = .nom := by cases x.cas <;> decide
  have ha : row x.cas = .accusative ↔ x.cas = .acc := by cases x.cas <;> decide
  have hp : column x.count = .plural ↔ x.count = .pl := by cases x.count <;> decide
  by_cases h : NeuterPlural x <;>
    simp [standing,PronounScope.exactShi.iff_spec,PronounScope.exactSut.iff_spec,
      PronounScope.shiSpec,PronounScope.sutSpec,short_iff,h,Strong,hn,hm,ha,hp]

def kind (x : Input) := if x.satr then Kind.nonRoot else x.origin
def markers (x : Input) := if x.satr then [Sound.«ṛ»] else x.marks

def src (x : Input) : Source :=
  ⟨x.word,kind x,markers x,x.compound,if standing x then .strong else .weakCase⟩

def position : B161.Case → Position
  | .nom | .acc => .direct | .ins => .instrumental | .dat => .dative
  | .abl => .ablative | .gen => .genitive | .loc => .locative

def env (x : Input) : Environ :=
  {sounds := x.word,neuter := x.gender == .neuter,position := some (position x.cas),
   ending := if shortI x then [.listed .i] else [],strong := standing x,
   bahu := x.bahu,urj := x.urj}

def part (x : Input) : Part :=
  ⟨x.word,x.satr,x.abhyasta,x.gender == .neuter,if standing x then .strong else .other,
    .other,.suffixOnly⟩

def general (x : Input) (w : Stem) :=
  check markerN ⟨src x,w⟩ || check yujN ⟨src x,w⟩ || check strongN ⟨env x,w⟩

def eligible (x : Input) :=
  kind x = .anc true ∨
  ((Sound.u ∈ markers x ∨ Sound.«ṛ» ∈ markers x ∨ Sound.«ḷ» ∈ markers x) ∧
    (kind x = .nonRoot ∨ kind x = .fromNonRoot)) ∨
  (kind x = .yujJoin ∧ x.compound = false) ∨
  (x.gender = .neuter ∧ ¬ (x.bahu = true ∧ x.urj = true) ∧
    ∃ z, x.word.getLast? = some z ∧ (Augments.Jhal z ∨ Augments.Ac z))

def exceptionAt (x : Input) := x.abhyasta = true ∧ x.satr = true ∧ Strong x

theorem general_iff (x : Input) (w : Stem) :
    general x w = true ↔ Strong x ∧ eligible x ∧ Augments.Augmented x.word w := by
  simp only [general,Bool.or_eq_true,exactMarker.iff_spec,exactYuj.iff_spec,
    exactStrong.iff_spec,MarkerN,YujN,StrongN,Ugit,src,env,beq_iff_eq,eligible]
  by_cases h : Strong x
  · simp [standing_iff,h,or_and_right,and_assoc,or_assoc]
  · simp [standing_iff,h]

def allow (x : Input) (w : Stem) :=
  let p := part x
  if redup p then check keep ⟨p,w⟩ || check (optionN (fun q => redup q && q.neuter)) ⟨p,w⟩
  else general x w

def Reading (x : Input) (w : Stem) :=
  (exceptionAt x ∧ (w = x.word ∨ (x.gender = .neuter ∧ Augments.Augmented x.word w))) ∨
  (¬ exceptionAt x ∧ Strong x ∧ eligible x ∧ Augments.Augmented x.word w)

theorem redup_iff (x : Input) : Redup (part x) ↔ exceptionAt x := by
  simp [Redup,part,standing_iff,exceptionAt]

theorem allow_iff (x : Input) (w : Stem) : allow x w = true ↔ Reading x w := by
  by_cases h : exceptionAt x
  · simp only [allow,redup_ok,redup_iff,h,if_true,Bool.or_eq_true,
      exactNoN.iff_spec,exactBoth.iff_spec,Reading,Both]
    cases hg : x.gender <;> simp [part,hg]
  · simp [allow,redup_ok,redup_iff,h,general_iff,Reading]

def pool (x : Input) := x.word :: (Integration.Nasal.place x.word).toList
def forms (x : Input) := (pool x).filter (allow x)

theorem pool_iff (x : Input) (w : Stem) :
    w ∈ pool x ↔ w = x.word ∨ Augments.Augmented x.word w := by
  rw [pool,List.mem_cons,Integration.Nasal.place,Integration.Nasal.placement_eq,
    ← Augments.num_ok]
  cases x.word.any B163.vowel <;> simp [B163.num,Integration.Nasal.dental,eq_comm]

-- connects: Panini.Certified.Declension | Panini.Certified.NasalPositions | strong_iff | The neuter plural replacement creates a strong site and the abhyasta option survives both general insertion licenses.
-- connects: Panini.Certified.PronounScope | Panini.Certified.NasalPositions | strong_iff | Independent yuj requires the actual strong designation of the following case ending.
theorem strong_iff (x : Input) (w : Stem) : w ∈ forms x ↔ Reading x w := by
  rw [forms,List.mem_filter,pool_iff,allow_iff]
  refine and_iff_right_of_imp ?_
  rintro (⟨_,e|⟨_,e⟩⟩ | ⟨_,_,_,e⟩)
  · exact .inl e
  · exact .inr e
  · exact .inr e

theorem unique_entries (x : Input) : (forms x).Nodup := by
  unfold forms
  apply List.Pairwise.filter
  unfold pool Integration.Nasal.place
  rw [Integration.Nasal.placement_eq]
  split
  · rename_i hv
    have h : x.word ≠ B163.num x.word := by
      intro e
      have k := B163.num_length x.word hv
      rw [← e] at k
      omega
    simp [show x.word ≠ B163.insertAfterVowel Integration.Nasal.dental x.word from h]
  · simp

theorem bound (x : Input) : (forms x).length ≤ 2 := by
  apply Nat.le_trans (List.length_filter_le ..)
  unfold pool
  cases Integration.Nasal.place x.word <;> simp

theorem productive (x : Input) : (∃ w, w ∈ forms x) ↔
    exceptionAt x ∨ (Strong x ∧ eligible x ∧ ∃ v ∈ x.word, Augments.Ac v) := by
  simp only [strong_iff,Reading,← Augments.num_ok,List.any_eq_true,ac_ok]
  constructor
  · rintro ⟨_,⟨h,_⟩|⟨_,hs,he,hv,_⟩⟩
    · exact .inl h
    · exact .inr ⟨hs,he,hv⟩
  · by_cases h : exceptionAt x
    · exact fun _ => ⟨_,.inl ⟨h,.inl rfl⟩⟩
    · rintro (he|⟨hs,he,hv⟩)
      · exact (h he).elim
      · exact ⟨_,.inr ⟨h,hs,he,hv,rfl⟩⟩

end Strong

/-!
## Neuter ik and the four lexical endings

Work at the ik decision before competing nuṭ or further adjustments
of masculine or neuter quantity. The input is the full current stem
and case boundary, including onset after any ending edits. The technical
citation, which can differ from the sounds, identifies observed uses
of anaṅ. As in B163.fourForms, a Vedic dual of a special stem is tested
first, followed by licensed anaṅ, then ordinary num. Use the full dual
scope of Certified.NasalPositions. Only the residual stems use the
common-gender analysis of Gālava. No unlisted extension is inferred.

This pass does not issue the separate strong-ending prescription. If
both it and the ordinary ik prescription apply to the same boundary,
their proposed stems agree. The asMasculine field records treatment under the selected school.
-/
namespace Neuter

structure Input where
  site : EndingSite
  technical : Stem
  corpus : List VedicSubstitutes.Token := []
  school : B163.School := .ordinary
  ground : String := ""
  masculine : List String := []

structure Result where
  form : Form
  asMasculine : Bool := false
  deriving DecidableEq

def full (x : Input) := x.site.left ++ x.site.last.sounds
def cited (x : Input) : EndingSite := {x.site with ending := x.technical}
def replace (x : Input) (tail : Stem) : Form :=
  let base := (full x).dropLast
  ⟨base ++ tail,some base.length⟩

def an : Stem := [.listed .a,.listed .n]
def ii : Stem := [.ii]

def dual (x : Input) := check (change dualVedic ii) ⟨x.site,replace x ii⟩

def takesAn (x : Input) :=
  check (change (fun q => obliqueCase q.env) an) ⟨x.site,replace x an⟩ ||
    VedicSubstitutes.vedicAn ⟨x.corpus,⟨cited x,replace x an⟩⟩

def common (x : Input) : Common :=
  ⟨x.site.env,x.ground,x.masculine,x.school⟩

def asMale (x : Input) :=
  match x.site.last with
  | .known _ => false
  | .other _ => check NasalPositions.masculine ⟨common x,⟨full x,true⟩⟩

def nasal (x : Input) := check ikN ⟨x.site.env,B163.num (full x)⟩

def select (x : Input) : Result :=
  if dual x then ⟨replace x ii,false⟩
  else if takesAn x then ⟨replace x an,false⟩
  else if asMale x then ⟨⟨full x,none⟩,true⟩
  else if nasal x then ⟨⟨B163.num (full x),none⟩,false⟩
  else ⟨⟨full x,none⟩,false⟩

def Known (x : Input) := ∃ k, x.site.last = .known k

def Dual (x : Input) := x.site.vedic = true ∧ x.site.dual = true ∧
  (∃ p, x.site.position = some p) ∧ Known x

def Observed (x : Input) :=
  x.site.vedic = true ∧ ∃ tok ∈ VedicSubstitutes.vedicTokens ++ x.corpus,
    tok.lemma = full x ∧ tok.position = x.site.position ∧ tok.ending = x.technical ∧
    tok.dual = x.site.dual ∧
    ∃ z ∈ ([[.listed .a],[.aa],[.listed .a,.listed .n],[.aa,.listed .n],
      [.listed .a,.listed .«ṇ»],[.aa,.listed .«ṇ»]] : List Stem),
      tok.observed = tok.lemma.dropLast ++ z

def An (x : Input) :=
  (ObliqueCase x.site.env ∨ Observed x) ∧ Known x

def Male (x : Input) :=
  ¬Known x ∧ x.school = .galava ∧ EndsIk (full x) ∧ ObliqueCase x.site.env ∧
    x.ground ∈ x.masculine

def Ik (x : Input) := EndsIk (full x) ∧ VowelCase x.site.env

theorem replace_eq (x : Input) (tail : Stem) (k : B163.Four)
    (h : x.site.last = .known k) : replace x tail =
      ⟨x.site.left ++ k.front ++ tail,some (x.site.left.length + k.front.length)⟩ := by
  simp [replace,full,h,Lexeme.sounds,← List.append_assoc]

theorem known_iff (x : Input) (tail : Stem) :
    Changed ⟨x.site,replace x tail⟩ tail ↔ Known x := by
  exact ⟨fun ⟨k,h,_⟩ => ⟨k,h⟩, fun ⟨k,h⟩ => ⟨k,h,replace_eq x tail k h⟩⟩

theorem dual_iff (x : Input) : dual x = true ↔ Dual x := by
  rw [dual,ii,exactDual.iff_spec]
  simp only [Dual,ii,known_iff,and_assoc]

theorem an_iff (x : Input) : takesAn x = true ↔ An x := by
  rw [takesAn,Bool.or_eq_true,an,exactAn.iff_spec,VedicSubstitutes.exactVedicAn.iff_spec]
  change (ObliqueCase x.site.env ∧ Changed ⟨x.site,replace x an⟩ an ∨
    Observed x ∧ Changed ⟨x.site,replace x an⟩ an) ↔ _
  rw [known_iff,← or_and_right]
  rfl

theorem male_iff (x : Input) : asMale x = true ↔ Male x := by
  cases h : x.site.last <;>
    simp [asMale,h,Male,Known,exactGalava.iff_spec,Galava,common,EndingSite.env,full]

theorem last_vowel (x : Input) (h : EndsIk (full x)) : (full x).any B163.vowel = true := by
  obtain ⟨z,hz,hi⟩ := h
  have hv : Augments.Ac z := by
    rcases hi with hi|hi|hi|hi <;> simp [Augments.Ac,hi]
  obtain ⟨p,hp⟩ := List.getLast?_eq_some_iff.mp hz
  rw [hp]
  simp [List.any_append,(ac_ok _).mpr hv]

theorem nasal_iff (x : Input) : nasal x = true ↔ Ik x := by
  rw [nasal,exactIk.iff_spec]
  change (true = true ∧ EndsIk (full x) ∧ VowelCase x.site.env ∧
    Augments.Augmented (full x) (B163.num (full x))) ↔ _
  exact ⟨fun ⟨_,h,v,_⟩ => ⟨h,v⟩,fun ⟨h,v⟩ =>
    ⟨rfl,h,v,(Augments.num_ok ..).mp ⟨last_vowel x h,rfl⟩⟩⟩

def Accented (x : Input) (tail : Stem) (r : Result) :=
  ∃ k, x.site.last = .known k ∧
    r = ⟨⟨x.site.left ++ k.front ++ tail,some (x.site.left.length + k.front.length)⟩,false⟩

def WithNum (x : Input) (r : Result) :=
  ∃ w, Augments.Augmented (full x) w ∧ r = ⟨⟨w,none⟩,false⟩

def Reading (x : Input) (r : Result) :=
  (Dual x ∧ Accented x ii r) ∨ (¬ Dual x ∧
    ((An x ∧ Accented x an r) ∨ (¬ An x ∧
      ((Male x ∧ r = ⟨⟨full x,none⟩,true⟩) ∨ (¬ Male x ∧
        ((Ik x ∧ WithNum x r) ∨ (¬ Ik x ∧ r = ⟨⟨full x,none⟩,false⟩)))))))

theorem accent_iff (x : Input) (tail : Stem) (r : Result) (h : Known x) :
    (⟨replace x tail,false⟩ : Result) = r ↔ Accented x tail r := by
  constructor
  · rintro rfl
    obtain ⟨k,hk⟩ := h
    exact ⟨k,hk,by rw [replace_eq x tail k hk]⟩
  · rintro ⟨k,hk,rfl⟩
    rw [replace_eq x tail k hk]

theorem num_iff (x : Input) (r : Result) (h : Ik x) :
    (⟨⟨B163.num (full x),none⟩,false⟩ : Result) = r ↔ WithNum x r := by
  constructor
  · rintro rfl
    exact ⟨_,(Augments.num_ok ..).mp ⟨last_vowel x h.1,rfl⟩,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    rw [((Augments.num_ok ..).mpr hw).2]

-- connects: Panini.Certified.NasalPositions | Panini.Certified.VedicSubstitutes | neuter_iff | The Vedic dual precedes ordinary and witnessed anaṅ, while Gālava can displace num on a residual ik stem.
theorem neuter_iff (x : Input) (r : Result) : select x = r ↔ Reading x r := by
  by_cases d : Dual x
  · simp [select,dual_iff,d,Reading,accent_iff x ii r d.2.2.2]
  by_cases a : An x
  · simp [select,dual_iff,an_iff,d,a,Reading,accent_iff x an r a.2]
  by_cases m : Male x
  · simp [select,dual_iff,an_iff,male_iff,d,a,m,Reading]
    exact eq_comm
  by_cases k : Ik x
  · simp [select,dual_iff,an_iff,male_iff,nasal_iff,d,a,m,k,Reading,num_iff x r k]
  · simp [select,dual_iff,an_iff,male_iff,nasal_iff,d,a,m,k,Reading]
    exact eq_comm

theorem one_result (x : Input) : ∃ r, Reading x r ∧ ∀ z, Reading x z → z = r := by
  exact ⟨_,(neuter_iff ..).mp rfl,fun _ e => ((neuter_iff ..).mpr e).symm⟩

end Neuter

/-!
## The two successive m-marked additions in anaḍuh

Apply the strong-slot and address rules on the non-neuter reading.
The 7.1.98 SLP spelling Á encodes the prescribed high long vowel.
The initial stage is shared with catur. Only anaḍuh in su can receive
the subsequent nasal. The new accent, if present, is left on the very
same vowel. The result stops before yaṇ and h loss.
-/
namespace Oxen

open Integration.Strong (slp)

structure Input where
  left : Stem
  head : EndingChanges.Head
  cas : B161.Case
  number : B161.Count
  address : Bool

def boundary (x : Input) : EndingChanges.Environment :=
  {affix := .sup (B161.source x.cas x.number),address := x.address}

def shortVowel (b : Bool) : Phone := if b then .listed .a else .aa

def stem : EndingChanges.Head → Stem
  | .anaduh => B163.SuLexeme.anaduh.body
  | .catur => [.listed .c,.listed .a,.listed .t,.listed .u,.listed .r]
  | _ => []

def first (x : Input) (b : Bool) :=
  B163.insertAfterVowel (shortVowel b) (stem x.head)

def encoded (x : Input) (b : Bool) :=
  (x.left.map slp) ++ (first x b).map (fun ph => if ph == .aa then 'Á' else slp ph)

def stage (x : Input) (b : Bool) : EndingChanges.Noun :=
  {head := x.head,left := x.left.map slp,site := boundary x,
   result := (if b then "am" else "ām",encoded x b)}

def prior (x : Input) (b : Bool) := EndingChanges.augmentRun b (stage x b)

def First (x : Input) := x.cas = .nom ∧ x.number = .sg
def Strong (x : Input) := x.cas = .nom ∨ (x.cas = .acc ∧ x.number ≠ .pl)

theorem su_iff (x : Input) : EndingChanges.Su (boundary x) ↔ First x := by
  simp only [EndingChanges.Su,boundary,First]
  cases x.cas <;> cases x.number <;> decide

theorem boundary_strong (x : Input) : EndingChanges.Strong (boundary x) ↔ Strong x := by
  simp only [EndingChanges.Strong,boundary,Strong]
  cases x.cas <;> cases x.number <;> decide

theorem prior_iff (x : Input) (b : Bool) : prior x b = true ↔
    (x.head = .anaduh ∨ x.head = .catur) ∧
      (if b then First x ∧ x.address = true else Strong x ∧ ¬ (First x ∧ x.address = true)) := by
  have ha : EndingChanges.Call (boundary x) ↔ First x ∧ x.address = true := by
    rw [EndingChanges.Call,su_iff]
    rfl
  have c (h : x.head = .catur) :
      encoded x b = x.left.map slp ++ (if b then "catuar".toList else "catuÁr".toList) := by
    unfold encoded first
    rw [h]
    cases b <;> rfl
  have o (h : x.head = .anaduh) :
      encoded x b = x.left.map slp ++ (if b then "anaquah".toList else "anaquÁh".toList) := by
    unfold encoded first
    rw [h]
    cases b <;> rfl
  by_cases hc : x.head = .catur
  · specialize c hc
    cases b <;>
      simp [prior,EndingChanges.exactLongAugment.iff_spec,EndingChanges.exactShortAugment.iff_spec,
        EndingChanges.LongAugment,EndingChanges.ShortAugment,EndingChanges.Gives,
        stage,hc,ha,boundary_strong,c]
  by_cases ho : x.head = .anaduh
  · specialize o ho
    cases b <;>
      simp [prior,EndingChanges.exactLongAugment.iff_spec,EndingChanges.exactShortAugment.iff_spec,
        EndingChanges.LongAugment,EndingChanges.ShortAugment,EndingChanges.Gives,
        stage,ho,ha,boundary_strong,o]
  cases b <;>
    simp [prior,EndingChanges.exactLongAugment.iff_spec,EndingChanges.exactShortAugment.iff_spec,
      EndingChanges.LongAugment,EndingChanges.ShortAugment,stage,ho,hc]

def withVowel (x : Input) (b : Bool) : Form :=
  ⟨x.left ++ first x b,if b then none else some (x.left.length + 5)⟩

def after (x : Input) (b : Bool) : Form :=
  let f := withVowel x b
  {f with body := B163.num f.body}

def checkN (x : Input) (b : Bool) :=
  check oxN ⟨⟨x.left,if x.head == .anaduh then "anaḍuh" else "",
    EndingChanges.su (boundary x),b⟩,(after x b).body⟩

def beforeH (x : Input) (b : Bool) : Stem :=
  x.left ++ [.listed .a,.listed .n,.listed .a,.listed .«ḍ»,.listed .u,shortVowel b]

theorem cuts (x : Input) (b : Bool) (h : x.head = .anaduh) :
    (withVowel x b).body = beforeH x b ++ [.listed .h] ∧
    (after x b).body = beforeH x b ++ [.listed .n,.listed .h] := by
  let p := x.left ++ ([.listed .a,.listed .n,.listed .a,.listed .«ḍ»,.listed .u] : Stem)
  have e : (withVowel x b).body = p ++ [shortVowel b,.listed .h] := by
    simp only [withVowel,first,p,h,List.append_assoc]
    cases b <;> rfl
  have v : B163.vowel (shortVowel b) = true := by cases b <;> rfl
  change _ ∧ B163.num (withVowel x b).body = _
  rw [e,B163.num_at_last_vowel _ _ _ v rfl]
  simp [beforeH,p]

theorem checkN_iff (x : Input) (b : Bool) :
    checkN x b = true ↔ x.head = .anaduh ∧ First x := by
  have hs : EndingChanges.su (boundary x) = true ↔ First x := by
    rw [← su_iff,EndingChanges.su,beq_iff_eq]
    rfl
  rw [checkN,exactOx.iff_spec]
  by_cases h : x.head = .anaduh
  · simp [OxN,h,hs,(cuts x b h).2,beforeH,shortVowel]
  · simp [OxN,h]

def licenses (x : Input) (b : Bool) := prior x b && checkN x b

theorem licenses_iff (x : Input) (b : Bool) :
    licenses x b = true ↔ x.head = .anaduh ∧ First x ∧ b = x.address := by
  rw [licenses,Bool.and_eq_true,prior_iff,checkN_iff]
  by_cases h : x.head = .anaduh
  · by_cases f : First x
    · have strong : Strong x := .inl f.1
      cases b <;> cases e : x.address <;> simp [f,h,strong]
    · simp [f]
  · simp [h]

def paths (x : Input) :=
  ([false,true].filter (licenses x)).map fun b => (withVowel x b,after x b)

def Ordered (x : Input) (u w : Form) :=
  x.head = .anaduh ∧ First x ∧
  u.body = beforeH x x.address ++ [.listed .h] ∧
  w.body = beforeH x x.address ++ [.listed .n,.listed .h] ∧
  u.newUdatta = (if x.address then none else some (x.left.length + 5)) ∧
  w.newUdatta = u.newUdatta

-- connects: Panini.Certified.EndingChanges | Panini.Certified.NasalPositions | ox_iff | The actual vowel chosen by the address exception becomes the last vowel for num in su.
theorem ox_iff (x : Input) (u w : Form) : (u,w) ∈ paths x ↔ Ordered x u w := by
  simp only [paths,List.mem_map,List.mem_filter,licenses_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨_,h,f,rfl⟩,rfl,rfl⟩
    exact ⟨h,f,(cuts x _ h).1,(cuts x _ h).2,rfl,rfl⟩
  · rintro ⟨h,f,hu,hw,au,aw⟩
    refine ⟨x.address,⟨by cases x.address <;> simp,h,f,rfl⟩,?_,?_⟩
    · cases u
      simp only at hu au
      rw [← (cuts x _ h).1] at hu
      cases hu
      cases au
      rfl
    · cases w
      simp only at hw aw
      rw [← (cuts x _ h).2] at hw
      cases hw
      cases aw
      rw [au]
      rfl

end Oxen

/-!
## The extra nasal in pītvīnam

Four simple lexical readings of an earlier action, including iṣṭvā
from desire as a control for the homograph from yaj. Use the ordinary
counterparts at the citation boundary of 48–49, after independent
changes of the root and of the t in iṣṭvā. The two nonfinite actions
are noniterated. No compound or additional dictionary entry is assumed.
In this pass enumerate retention and the replacements of ā by īnam
and ī. Extension by yak belongs to the separate 47 pass. These local
permissions imply no claim of attestation for a particular clause.
-/
namespace Earlier

inductive Action where
  | sacrifice | desire | drink | bathe
  deriving DecidableEq

structure Input where
  action : Action
  vedic : Bool
  agent : Nat
  mainAgent : Nat
  time : Nat
  mainTime : Nat
  companions : List (String × Nonfinite.Scope) := []
  pending : List Nat := []

def raw : Action → Stem
  | .sacrifice | .desire => [.listed .i,.listed .«ṣ»,.listed .«ṭ»,.listed .v,.aa]
  | .drink => [.listed .p,.ii,.listed .t,.listed .v,.aa]
  | .bathe => [.listed .s,.listed .n,.aa,.listed .t,.listed .v,.aa]

def lexical : Action → Root
  | .sacrifice => .yaj | .desire => .desireIs | .drink => .drinkPa | .bathe => .other

def key : Action → String
  | .sacrifice => "yaj" | .desire => "iṣ.desire" | .drink => "pā.drink" | .bathe => "snā"

def entry : Action → Nonfinite.Root
  | .sacrifice => .other 0 | .desire => .other 1 | .drink => .other 2 | .bathe => .other 3

def proposal (x : Input) (veto : Bool) : Nonfinite.Sequence :=
  let base : Nonfinite.Input := {root := entry x.action,out := .defer}
  let parts := Nonfinite.attach base .ktva
  {i := {base with out := if veto then .block parts else .build parts},
   agent := x.agent,mainAgent := x.mainAgent,time := x.time,mainTime := x.mainTime,
   upapadas := x.companions,unfilled := x.pending}

def grant (x : Input) :=
  Nonfinite.earlier (proposal x false) && !Nonfinite.veto (proposal x true)

def Earlier (x : Input) := x.agent = x.mainAgent ∧ x.time < x.mainTime ∧
  ∀ m ∈ x.companions, m.2 ≠ .actionOrder

def Closed (x : Input) := (∃ m ∈ x.companions, m.1 = "yad") ∧ x.pending = []

theorem grant_iff (x : Input) : grant x = true ↔ Earlier x ∧ ¬ Closed x := by
  have eligible : Nonfinite.earlier (proposal x false) = true ↔ Earlier x := by
    simp [Nonfinite.exactEarlier.iff_spec,Nonfinite.EarlierSpec,Nonfinite.Prior,
      Nonfinite.Takes,Nonfinite.Form,proposal,Nonfinite.attach,Earlier]
  have blocked : Nonfinite.veto (proposal x true) = true ↔ Closed x ∧ Earlier x := by
    simp [Nonfinite.exactVeto.iff_spec,Nonfinite.VetoSpec,Nonfinite.Prior,Nonfinite.Blocks,
      Nonfinite.Form,proposal,Nonfinite.attach,Closed,Earlier,and_assoc]
  rw [grant,Bool.and_eq_true,eligible,Bool.not_eq_true',← Bool.not_eq_true,blocked]
  exact and_congr_right fun h => by simp [h]

def longI (x : Input) :=
  let text := (spell (raw x.action)).toList
  VedicSubstitutes.snatvi ⟨x.vedic,⟨key x.action,String.mk text⟩,"ktvā",[],
    text.dropLast ++ ['ī']⟩

def withN (x : Input) (w : Stem) :=
  check inam ⟨⟨lexical x.action,raw x.action,grant x,x.vedic⟩,w⟩

def replacement (x : Input) := (raw x.action).dropLast ++ [.ii,.listed .n,.listed .a,.listed .m]

def longForm (x : Input) := (spell (raw x.action)).toList.dropLast ++ ['ī']

def options (x : Input) : List (List Char) :=
  let plain := (spell (raw x.action)).toList
  (if grant x then plain :: (if longI x then [longForm x] else []) else []) ++
    if withN x (replacement x) then [(spell (replacement x)).toList] else []

def FinalI (a : Action) (w : List Char) :=
  (a = .drink ∧ w = "pītvī".toList) ∨ (a = .bathe ∧ w = "snātvī".toList)

def InamAt (a : Action) (w : List Char) :=
  (a = .sacrifice ∧ w = "iṣṭvīnam".toList) ∨ (a = .drink ∧ w = "pītvīnam".toList)

def Retain (a : Action) (w : List Char) :=
  ((a = .sacrifice ∨ a = .desire) ∧ w = "iṣṭvā".toList) ∨
  (a = .drink ∧ w = "pītvā".toList) ∨ (a = .bathe ∧ w = "snātvā".toList)

theorem retain_iff (a : Action) (w : List Char) :
    w = (spell (raw a)).toList ↔ Retain a w := by
  cases a <;> simp only [Retain,reduceCtorEq,or_false,false_or,true_or,true_and,false_and]
  all_goals rfl

theorem i_iff (x : Input) (w : List Char) :
    longI x = true ∧ w = longForm x ↔ x.vedic = true ∧ FinalI x.action w := by
  rw [longI,VedicSubstitutes.exactSnatvi.iff_spec]
  unfold VedicSubstitutes.Snatvi
  rw [← VedicSubstitutes.longI_iff]
  rcases x with ⟨a,v,_,_,_,_,_,_⟩
  have p : (spell (raw .drink)).data = "pītvā".data := rfl
  have s : (spell (raw .bathe)).data = "snātvā".data := rfl
  cases a <;> simp [FinalI,longForm,key,p,s]

theorem inam_iff (x : Input) (w : List Char) :
    withN x (replacement x) = true ∧ w = (spell (replacement x)).toList ↔
      (Earlier x ∧ ¬ Closed x) ∧ x.vedic = true ∧ InamAt x.action w := by
  rw [withN,exactInam.iff_spec]
  cases h : x.action <;>
    simp [Inam,grant_iff,InamAt,replacement,lexical,h,raw,Integration.Nasal.spell,
      Integration.Nasal.iast,and_assoc,and_comm,and_left_comm]
  all_goals intros; rfl

-- connects: Panini.Certified.Nonfinite | Panini.Certified.NasalPositions | alternatives_iff | The same-agent ktvā must escape the self-contained yad veto before the special īnam reading can exist.
-- connects: Panini.Certified.NasalPositions | Panini.Certified.VedicSubstitutes | alternatives_iff | Only drinking pā admits both changes of the original final ā in this lexicon.
theorem alternatives_iff (x : Input) (w : List Char) : w ∈ options x ↔
    (Earlier x ∧ ¬ Closed x) ∧
      (Retain x.action w ∨ (x.vedic = true ∧ (FinalI x.action w ∨ InamAt x.action w))) := by
  simp only [options,List.mem_append,List.mem_ite_nil_right,List.mem_cons,List.not_mem_nil,
    or_false,inam_iff,i_iff,grant_iff,retain_iff,and_or_left,or_assoc]

theorem productive (x : Input) :
    (∃ w, w ∈ options x) ↔ Earlier x ∧ ¬ Closed x := by
  constructor
  · rintro ⟨w,h⟩
    exact ((alternatives_iff ..).mp h).1
  · intro h
    exact ⟨_,(alternatives_iff ..).mpr ⟨h,.inl ((retain_iff ..).mp rfl)⟩⟩

theorem bound (x : Input) : (options x).length ≤ 3 := by
  unfold options
  dsimp only
  split <;> split <;> simp <;> split <;> simp

end Earlier

/-! ## Agreement on the overlap and concrete boundary checks -/

namespace Strong

def ordinaryIk (x : Input) : Neuter.Input :=
  {site := ⟨[],.other x.word,some (position x.cas),(env x).ending,false,false⟩,
   technical := if x.cas == .nom then [.listed .j,.listed .a,.listed .s]
     else [.listed .«ś»,.listed .a,.listed .s]}

/-- In the direct plural of an ordinary ik-final neuter, śi is both
strong and a living vowel-initial case ending. Independent paths must
converge, and the common result grows by one segment. -/
theorem same_cut (x : Input) (pl : NeuterPlural x) (ik : EndsIk x.word)
    (plain : x.satr = false) (clear : ¬ (x.bahu = true ∧ x.urj = true)) :
    let w := (Neuter.select (ordinaryIk x)).form.body
    (∀ u, u ∈ forms x ↔ u = w) ∧ w.length = x.word.length + 1 := by
  have vowel := Neuter.last_vowel (ordinaryIk x) ik
  change x.word.any B163.vowel = true at vowel
  have put := (Augments.num_ok x.word _).mp ⟨vowel,rfl⟩
  have live : Neuter.Ik (ordinaryIk x) := by
    refine ⟨ik,⟨_,rfl⟩,.listed .i,[],?_,by decide⟩
    change (env x).ending = _
    simp [env,(short_iff _).mpr pl]
  have nk : ¬ Neuter.Known (ordinaryIk x) := by
    simp [Neuter.Known,ordinaryIk]
  have hs : Neuter.select (ordinaryIk x) = ⟨⟨B163.num x.word,none⟩,false⟩ := by
    apply (Neuter.neuter_iff ..).mpr
    refine .inr ⟨fun h => nk h.2.2.2,.inr ⟨fun h => nk h.2,.inr ⟨?_,.inl ⟨live,_,put,rfl⟩⟩⟩⟩
    intro h
    cases h.2.1
  have he : eligible x := by
    obtain ⟨z,hz,hik⟩ := ik
    refine .inr (.inr (.inr ⟨pl.2.2,clear,z,hz,.inr ?_⟩))
    rcases hik with h|h|h|h <;> simp [Augments.Ac,h]
  rw [hs]
  refine ⟨fun u => ?_,B163.num_length _ vowel⟩
  have hn : ¬ exceptionAt x := by simp [exceptionAt,plain]
  have strong : Strong x := .inl pl
  rw [strong_iff]
  simp [Reading,hn,strong,he,← Augments.num_ok,vowel,eq_comm]

example : let trapu : Input :=
      {word := [.listed .t,.listed .r,.listed .a,.listed .p,.listed .u],
       gender := .neuter,cas := .acc,count := .pl}
    (forms trapu).map spell = ["trapun"] ∧
    spell (Neuter.select (ordinaryIk trapu)).form.body = "trapun" := by decide

private def yuj : Input :=
  {word := [.listed .y,.listed .u,.listed .j],gender := .masculine,cas := .nom,
   count := .du,origin := .yujJoin,marks := [.i]}

example : (forms yuj).map spell = ["yunj"] ∧ forms {yuj with compound := true} = [] ∧
    forms {yuj with origin := .yujMeditate} = [] ∧
    forms {yuj with cas := .acc,count := .pl} = [] := by decide

private def dadat : Input :=
  {word := [.listed .d,.listed .a,.listed .d,.listed .a,.listed .t],gender := .neuter,
   cas := .nom,count := .pl,satr := true,abhyasta := true}

example : (forms dadat).map spell = ["dadat","dadant"] ∧
    (forms {dadat with gender := .masculine}).map spell = ["dadat"] ∧
    (forms {dadat with abhyasta := false}).map spell = ["dadant"] ∧
    forms {dadat with count := .du} = [] := by decide

private def urj : Input :=
  {word := [.listed .b,.listed .a,.listed .h,.uu,.listed .r,.listed .j],
   gender := .neuter,cas := .acc,count := .pl,bahu := true,urj := true}

example : forms urj = [] ∧
    (forms {urj with bahu := false}).map spell = ["bahūnrj"] := by decide

end Strong

namespace Neuter

private def bones : Input :=
  {site := ⟨[],.known .asthi,some .instrumental,[.aa],false,false⟩,
   technical := [.listed .«ṭ»,.aa]}

example : select bones =
      ⟨⟨[.listed .a,.listed .s,.listed .th,.listed .a,.listed .n],some 3⟩,false⟩ ∧
    select {bones with site := {bones.site with left := [.listed .a,.listed .n]}} =
      ⟨⟨[.listed .a,.listed .n,.listed .a,.listed .s,.listed .th,.listed .a,.listed .n],
        some 5⟩,false⟩ := by decide

private def eyes : Input :=
  {site := ⟨[],.known .aksi,some .direct,[.ii],true,true⟩,technical := [.listed .au]}

example : select eyes = ⟨⟨[.listed .a,.listed .k,.listed .«ṣ»,.ii],some 3⟩,false⟩ ∧
    select {eyes with site := {eyes.site with ending := []}} = select eyes ∧
    select {eyes with site := {eyes.site with vedic := false}} =
      ⟨⟨[.listed .a,.listed .k,.listed .«ṣ»,.listed .i,.listed .n],none⟩,false⟩ := by decide

private def witnessed : Input :=
  {site := {bones.site with vedic := true,ending := [.listed .bh,.listed .i,.listed .s]},
   technical := [.listed .bh,.listed .i,.listed .s]}

/- Changing only the technical citation destroys the match with this token. -/
example : select witnessed = select bones ∧
    select {witnessed with technical := [.listed .m,.listed .a,.listed .t,.listed .u,.listed .p]} =
      ⟨⟨[.listed .a,.listed .s,.listed .th,.listed .i],none⟩,false⟩ := by decide

private def pilu : Input :=
  {site := ⟨[],.other [.listed .p,.ii,.listed .l,.listed .u],some .dative,[.listed .e],
       false,false⟩,technical := [.listed .«ṅ»,.listed .e],school := .galava,
   ground := "fruit",masculine := ["tree"]}

/- The last test changes the supplied inventory to check the shared-ground condition. -/
example : spell (select pilu).form.body = "pīlun" ∧
    (select pilu).asMasculine = false ∧
    select {pilu with site := {pilu.site with ending := []}} = ⟨⟨full pilu,none⟩,false⟩ ∧
    select {pilu with masculine := ["fruit"]} = ⟨⟨full pilu,none⟩,true⟩ := by decide

end Neuter

namespace Oxen

private def ox : Input := ⟨[],.anaduh,.nom,.sg,false⟩
private def dear : Input :=
  ⟨[.listed .p,.listed .r,.listed .i,.listed .y,.listed .a],.catur,.nom,.sg,false⟩
def read (x : Input) :=
  (paths x).map fun p => (spell p.1.body,spell p.2.body,p.2.newUdatta)

example : read ox = [("anaḍuāh","anaḍuānh",some 5)] ∧
    read {ox with address := true} = [("anaḍuah","anaḍuanh",none)] ∧
    prior {ox with number := .du} false = true ∧ read {ox with number := .du} = [] ∧
    prior dear false = true ∧ read dear = [] := by
  decide

end Oxen

namespace Earlier

private def drink : Input :=
  {action := .drink,vedic := true,agent := 2,mainAgent := 2,time := 1,mainTime := 3}

example : (options drink).map String.mk = ["pītvā","pītvī","pītvīnam"] ∧
    (options {drink with action := .sacrifice}).map String.mk = ["iṣṭvā","iṣṭvīnam"] ∧
    (options {drink with action := .desire}).map String.mk = ["iṣṭvā"] ∧
    (options {drink with vedic := false}).map String.mk = ["pītvā"] := by decide

example : options {drink with mainAgent := 1} = [] ∧ options {drink with time := 3} = [] ∧
    options {drink with companions := [("yad",.other)]} = [] ∧
    options {drink with companions := [("yad",.other)],pending := [4]} = options drink := by
  decide

end Earlier

end Panini.Whole.StemNasalPosition
