import Panini.Whole.Pass
import Panini.Grammar.Phonemes
import Panini.Certified.KrtQualifications
import Panini.Certified.StemEndings
import Panini.Certified.AugmentChoices
import Panini.Certified.NasalPositions
import Panini.Certified.StemLength
import Panini.Certified.LexicalChanges
import Panini.Certified.WordEndings

/-!
# Past kvasu, from register to the masculine nominative singular

One question is asked of a dated reading. Which active perfect participles
can express its agent through 3.2.105 + 107 or 3.2.108? We take the optional
participle branch exclusively. In ordinary speech the special liṭ exists
only for this replacement. Declining it does not generate finite liṭ here.

The five analysed entries are upa-sad, upa-śru, and bare vid (obtaining),
vid (knowing) and viś. The starting copies, active entitlement, the k and u
markers of kvasu, and a non-vocative strong su with singleton residue s are
fixed lexical or morphological data. No other perfect source, voice choice,
Vedic ending variant, accent or external sandhi. The output is a grammatical
prediction in this fragment, without an assertion of verse attestation.

Unlike PerfectBase (already selected kvasu, other roots), the special grant
is tested here. The copy of sad must disappear *before* counting vowels for
iṭ, and the preverb must stay outside that count. The 7.2.68 option preempts
the restriction of 67. Both branches keep their marker history through num.
This is separate from second singular thal, present śatṛ and finite aorists.

Kāśikā and Nyāsa on the past domain, kvasu, its u marker, and the sequence
of changes in upasedivān and upaśuśruvān
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.105.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.107.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.108.htm

Kāśikā on counting after copy loss and the two meanings of vid, and
Kāśikā with Nyāsa on length in a nominal ns cluster
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.10.htm
-/

namespace Panini.Whole.HymnPast

open Batch Certified
open B163 (Phone Stem)
open Integration.Nasal (spell)
open Grammar.Phonemes (to126)
open Sound
local instance : Coe Sound Phone := ⟨Phone.listed⟩

inductive Entry where
  | sit | hear | obtain | know | enter
  deriving DecidableEq

structure Input where
  word : Entry
  time : Tense.Calendar
  register : Tense.Register
  role : KrtQualifications.FunctionOf := .agent

def Entry.pre : Entry → Stem
  | .sit | .hear => [u,p,a]
  | _ => []

structure Pieces where
  copy : Stem
  first : Sound
  extra : Stem
  nucleus : Sound
  right : Stem

def Entry.pieces : Entry → Pieces
  | .sit => ⟨[s,a],s,[],a,[d]⟩
  | .hear => ⟨[«ś»,u],«ś»,[r],u,[]⟩
  | .obtain | .know => ⟨[v,i],v,[],i,[d]⟩
  | .enter => ⟨[v,i],v,[],i,[«ś»]⟩

def Pieces.left (z : Pieces) : Stem := z.first :: z.extra
def Pieces.root (z : Pieces) : Stem := z.left ++ (Phone.listed z.nucleus :: z.right)

def ordinary (x : Input) : KrtQualifications.Perfect :=
  let pre := if x.word.pre.isEmpty then [] else [spell x.word.pre]
  let root := spell x.word.pieces.root
  {time := x.time, root := root, prefixes := pre, role := x.role,
   speech := if x.register = .bhasa then .common else .otherVedic,
   proposed := .replace .lit .kvasu (pre ++ [root]) .regular}

/-- Vedic liṭ is available before the substitution test. -/
def hymn (x : Input) : Option Tense.Sign :=
  if Tense.vedicPerfect {time := x.time, speech := x.register, result := .give .lit}
  then some .lit else none

def licensed (x : Input) : Bool :=
  KrtQualifications.pastThree (ordinary x) ||
    (x.role == .agent && (hymn x).any fun h => Tense.tries .kvasu ⟨x.register,h,.kvasu⟩)

def Admitted (x : Input) :=
  Tense.Past x.time ∧ x.role = .agent ∧
    (x.register = .chandas ∨ x.word = .sit ∨ x.word = .hear)

open KrtQualifications in
theorem common_iff (x : Input) :
    pastThree (ordinary x) = true ↔
      x.register = .bhasa ∧ x.role = .agent ∧ Tense.Past x.time ∧
        (x.word = .sit ∨ x.word = .hear) := by
  have keys : ((ordinary x).root = "sad" ∨ (ordinary x).root = "vas dwell" ∨
      (ordinary x).root = "śru") ↔ x.word = .sit ∨ x.word = .hear := by
    change (spell x.word.pieces.root = "sad" ∨ spell x.word.pieces.root = "vas dwell" ∨
      spell x.word.pieces.root = "śru") ↔ _
    cases x.word <;> decide
  have reg : (ordinary x).speech = .common ↔ x.register = .bhasa := by
    simp [ordinary]
  have g : Grants (ordinary x) .kvasu
      ((ordinary x).prefixes ++ [(ordinary x).root]) .regular := Or.inl rfl
  rw [exactPastThree.iff_spec,PastThree,keys,and_iff_left g,Spoken,reg]
  simp only [show (ordinary x).role = x.role from rfl,
    show (ordinary x).time = x.time from rfl,and_assoc]

open Tense in
theorem hymn_iff (x : Input) :
    ((hymn x).any fun h => tries .kvasu ⟨x.register,h,.kvasu⟩) = true ↔
      Past x.time ∧ x.register = .chandas := by
  unfold hymn
  split <;> rename_i h
  · have g := (exactVedicPast.iff_spec _).mp h
    change Past x.time ∧ x.register = .chandas ∧ _ at g
    change tries .kvasu _ = true ↔ _
    exact iff_of_true ((exactKvasu.iff_spec _).mpr ⟨g.2.1,rfl,.inl rfl⟩) ⟨g.1,g.2.1⟩
  · exact iff_of_false (by simp) (fun g =>
      h ((exactVedicPast.iff_spec _).mpr ⟨g.1,g.2,rfl⟩))

-- connects: Panini.Certified.Tense | Panini.Certified.KrtQualifications | licensed_iff | Only a successful Vedic liṭ can feed 107. The ordinary branch admits just the two qualifying entries of this lexicon.
theorem licensed_iff (x : Input) : licensed x = true ↔ Admitted x := by
  rw [licensed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,common_iff,hymn_iff]
  cases h : x.register <;> simp [Admitted,h,and_assoc,and_left_comm,and_comm]

/-! Keep the changed aṅga and the iṭ decision separately recoverable. -/

def code (w : Stem) := w.map Integration.Strong.slp

def contractSite (z : Pieces) : StemEndings.Perfect :=
  {entry := String.mk (code z.root), initial := B165.letter z.first,
   copy := code z.copy, left := code z.left, nucleus := B165.letter z.nucleus,
   right := code z.right, markers := ['k','u'],
   out := code (z.left ++ ([e] : Stem) ++ z.right)}

def base (w : Entry) : Stem :=
  let z := w.pieces
  if StemEndings.perfectE (contractSite z) then z.left ++ ([e] : Stem) ++ z.right
  else z.copy ++ z.root

/-- The independent comparison fixes just the contracted entry.
The uncontracted reading retains both constituents in order. -/
def effective (w : Entry) : Stem :=
  if w = .sit then [s,e,d] else w.pieces.copy ++ w.pieces.root

open StemEndings in
theorem contract_iff (w : Entry) :
    perfectE (contractSite w.pieces) = true ↔ w = .sit := by
  rw [exactPerfect.iff_spec]
  constructor
  · rintro ⟨_,simple,_⟩
    have h := simple.2.2.1
    cases w <;> first | rfl | exact False.elim ((by decide : ¬ _ ) h)
  · rintro rfl
    exact ⟨⟨rfl,Or.inl (by decide)⟩,
      ⟨⟨'s',by decide,rfl⟩,⟨'d',by decide,rfl⟩,rfl,rfl⟩,rfl⟩

theorem base_eq (w : Entry) : base w = effective w := by
  simp only [base,contract_iff,effective]
  split <;> first | subst w; rfl | rfl

def trial (w : Entry) (host : Stem) (inserted : Bool) : AugmentChoices.Query :=
  {root := String.mk (code w.pieces.root), anga := code host, onset := 'v', tail := ['a','s'],
   out := if inserted then ['i','v','a','s'] else ['v','a','s'],
   affix := .vasu, pada := .para, lakara := .lit,
   gana := match w with | .obtain | .enter => 6 | .know => 2 | _ => 1,
   sense := if w = .obtain then .gain else .other}

open AugmentChoices in
/-- The bare realization is always accepted by the optional rule when
it applies, so that probe detects the whole special domain. -/
def permits (w : Entry) (host : Stem) (b : Bool) : Bool :=
  if vasuOptionRun (trial w host false) then vasuOptionRun (trial w host b)
  else vasuRun (trial w host b)

def WithIt (w : Entry) (b : Bool) : Prop :=
  (w = .sit ∧ b = true) ∨ ((w = .hear ∨ w = .know) ∧ b = false) ∨
  w = .obtain ∨ w = .enter

section
open AugmentChoices

theorem option_iff (w : Entry) (host : Stem) (b : Bool) :
    vasuOptionRun (trial w host b) = true ↔ w = .obtain ∨ w = .enter := by
  have siteOK : Site (trial w host b) := ⟨rfl,rfl,show Val 'v' from by unfold Val; decide⟩
  have result : Bare (trial w host b) ∨ Short (trial w host b) := by
    cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
  rw [exactVasuOption.iff_spec,VasuOption,and_iff_right siteOK,
    and_iff_right (show (trial w host b).affix = .vasu from rfl),and_iff_left result]
  simp only [trial]
  cases w <;> decide

theorem restriction_iff (w : Entry) (b : Bool) :
    vasuRun (trial w (effective w) b) = true ↔ (b = true ↔ w = .sit) := by
  have siteOK : Site (trial w (effective w) b) := ⟨rfl,rfl,show Val 'v' from by unfold Val; decide⟩
  have test : VasuSelect (trial w (effective w) b) ↔ w = .sit := by
    rw [← vasuSelect_iff]
    cases w <;> cases b <;> decide
  rw [exactVasu.iff_spec,Vasu,and_iff_right siteOK,
    and_iff_right (show (trial w (effective w) b).affix = .vasu from rfl),test]
  cases b <;> simp [Bare,Short,trial]

-- connects: Panini.Certified.StemEndings | Panini.Certified.AugmentChoices | permits_iff | Count the vowels on the contracted base before restoring upa, with the optional lexical grant taking precedence.
theorem permits_iff (w : Entry) (b : Bool) :
    permits w (base w) b = true ↔ WithIt w b := by
  simp only [permits,base_eq,option_iff]
  split <;> rename_i h
  · rw [option_iff]
    exact iff_of_true h (.inr (.inr h))
  · rw [restriction_iff]
    cases w <;> cases b <;> simp [WithIt] at h ⊢

end

/-! ## The strong ending

The common left context below is unbounded. Its last phone in this
application is the surviving v. Only a successful num insertion exposes
the nominal ns cluster. The s of su is lost first, then stem-final s.
-/

def nasalSite (front : Stem) : NasalPositions.Source :=
  ⟨front ++ ([a,s] : Stem),.nonRoot,[k,u],false,.strong⟩

open NasalPositions in
theorem nasal_eq (front : Stem) :
    markerN (nasalSite front) = [front ++ ([a,n,s] : Stem)] := by
  have aug : Augments.Augmented (front ++ ([a,s] : Stem)) (front ++ ([a,n,s] : Stem)) := by
    refine ⟨front,.listed .a,[.listed .s],rfl,?_,?_,rfl⟩
    · decide
    · simp only [List.mem_singleton]
      rintro _ rfl
      decide
  have member : front ++ ([a,n,s] : Stem) ∈ markerN (nasalSite front) :=
    (CompoundGender.check_iff markerN ⟨nasalSite front,_⟩).mp
      ((exactMarker.iff_spec _).mpr ⟨rfl,.inr ⟨.inl (show u ∈ [k,u] from by decide),.inl rfl⟩,aug⟩)
  unfold markerN applyNum at member ⊢
  split <;> simp_all

def quantity (front : Stem) : StemLength.Nominal × StemLength.ClusterSource :=
  (⟨⟨code front,'a',['n','s'],code (front ++ ([.aa,n,s] : Stem))⟩,.su,false⟩,.nominal)

def dropSu (front : Stem) : LexicalChanges.LossSite :=
  let left := (front ++ ([.aa,n] : Stem)).map to126
  ⟨left,.p .s,.neither,.su,false,.p .s,[],left ++ [.p .s]⟩

def dropS (front : Stem) : WordEndings.Edge :=
  let left := (front ++ ([.aa,n] : Stem)).map to126
  ⟨left,.p .s,true,left⟩

def finish (xs : Stem) : List String :=
  match xs.reverse with
  | .listed .s :: .listed .n :: .listed .a :: back =>
    let front := back.reverse
    if StemLength.nsRun (quantity front) && LexicalChanges.loss68 (dropSu front) &&
        WordEndings.dropCluster (dropS front)
    then [spell (front ++ ([.aa,n] : Stem))] else []
  | _ => []

-- connects: Panini.Certified.LexicalChanges | Panini.Certified.WordEndings | two_losses | su leaves exactly the cluster on which the final s is then removed.
theorem two_losses (front : Stem) :
    LexicalChanges.loss68 (dropSu front) = true ∧
    (dropSu front).out = (dropS front).front ++ [(dropS front).last] ∧
    WordEndings.dropCluster (dropS front) = true := by
  rw [LexicalChanges.exactEnding.iff_spec,WordEndings.exactDropCluster.iff_spec]
  refine ⟨⟨.inl ⟨rfl,.inl rfl⟩,rfl,rfl,rfl⟩,rfl,⟨rfl,?_,?_,rfl⟩⟩
  · change ¬ WordEndings.Vowel (.p .s)
    unfold WordEndings.Vowel
    decide
  · refine ⟨.p .n,?_,?_,fun _ => rfl⟩
    · simp [dropS,to126]
    · unfold WordEndings.Vowel
      decide

theorem finish_eq (front : Stem) :
    finish (front ++ ([a,n,s] : Stem)) = [spell (front ++ ([.aa,n] : Stem))] := by
  have len : StemLength.nsRun (quantity front) = true := by
    rw [StemLength.exactNS.iff_spec]
    refine ⟨.inl rfl,.inl ⟨rfl,rfl⟩,'A',.inl ⟨rfl,rfl⟩,?_⟩
    simp [quantity,code]
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨uLoss,_,sLoss⟩ := two_losses front
  simp [finish,len,uLoss,sLoss]

def nominative (front : Stem) : List String :=
  (NasalPositions.markerN (nasalSite front)).flatMap finish

-- connects: Panini.Certified.NasalPositions | Panini.Certified.StemLength | nominative_eq | The inserted nasal creates the exact ns cluster needed for nominal length before final losses.
theorem nominative_eq (front : Stem) :
    nominative front = [spell (front ++ ([.aa,n] : Stem))] := by
  simp [nominative,nasal_eq,finish_eq]

/-! ## Full analysis and bounded execution -/

structure Trace where
  anga : Stem
  inserted : Bool
  deriving DecidableEq

def choices (w : Entry) : List Bool := [false,true].filter (permits w (base w))

def contact (w : Entry) (host : Stem) (b : Bool) : Stem :=
  w.pre ++ host ++ (if b then [i,v] else [v] : Stem)

def run (x : Input) : List (Trace × String) :=
  if licensed x then
    (choices x.word).flatMap fun b =>
      (nominative (contact x.word (base x.word) b)).map fun y => (⟨base x.word,b⟩,y)
  else []

def Derives (x : Input) (t : Trace) (word : String) : Prop :=
  Admitted x ∧ t.anga = effective x.word ∧ WithIt x.word t.inserted ∧
    word = spell (x.word.pre ++ t.anga ++
      (if t.inserted then [i,v,.aa,n] else [v,.aa,n] : Stem))

theorem choices_iff (w : Entry) (b : Bool) : b ∈ choices w ↔ WithIt w b := by
  have h : b ∈ [false,true] := by cases b <;> decide
  simp only [choices,List.mem_filter,h,true_and,permits_iff]

theorem expand (x : Input) :
    run x = if licensed x then (choices x.word).map fun b =>
      (⟨effective x.word,b⟩,spell (contact x.word (effective x.word) b ++ ([.aa,n] : Stem)))
      else [] := by
  simp only [run,nominative_eq,base_eq,List.map_cons,List.map_nil,← List.map_eq_flatMap]

-- connects: Panini.Certified.KrtQualifications | Panini.Certified.AugmentChoices | sound_complete | The ordinary extension and Vedic route meet at the same kvasu site and feed all surviving augment choices to the strong ending.
-- connects: Panini.Certified.Tense | Panini.Certified.NasalPositions | sound_complete | The Vedic participial substitution carries its marked suffix through num and both losses to a word.
theorem sound_complete (x : Input) (t : Trace) (word : String) :
    (t,word) ∈ run x ↔ Derives x t word := by
  rw [expand]
  simp only [List.mem_ite_nil_right,licensed_iff,List.mem_map,choices_iff,
    Prod.mk.injEq,Derives]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨b,h,rfl,rfl⟩
    exact ⟨rfl,h,by cases b <;> simp [contact]⟩
  · rcases t with ⟨host,b⟩
    rintro ⟨rfl,h,rfl⟩
    exact ⟨b,h,rfl,by cases b <;> simp [contact]⟩

theorem progress (x : Input) : Admitted x ↔ ∃ t y, Derives x t y := by
  constructor
  · intro h
    let b := x.word == .sit
    refine ⟨⟨effective x.word,b⟩,_,h,rfl,?_,rfl⟩
    change WithIt x.word (x.word == .sit)
    cases x.word <;> simp [WithIt]
  · rintro ⟨_,_,h,_⟩
    exact h

def pipeline : Pass Input Trace String :=
  ⟨Admitted,Derives,run,sound_complete,progress⟩

theorem productive (x : Input) : run x ≠ [] ↔ Admitted x :=
  (pipeline.productive x).symm

theorem continuation {x : Input} (hx : Admitted x) {b : Bool} (h : WithIt x.word b) :
    ∃ y, (⟨effective x.word,b⟩,y) ∈ run x :=
  ⟨_,(sound_complete _ _ _).mpr ⟨hx,rfl,h,rfl⟩⟩

/-- One traversal of the supplied finite calendar per licence test.
There are two possible suffix decisions and no recursive grammar call.
Each continuation is a singleton even with an arbitrary left context. -/
theorem bounded (x : Input) : (run x).length ≤ 2 := by
  rw [expand]
  split
  · rw [List.length_map]
    exact List.length_filter_le _ _
  · decide

theorem two_iff (x : Input) :
    (run x).length = 2 ↔ Admitted x ∧ (x.word = .obtain ∨ x.word = .enter) := by
  rw [expand]
  split <;> rename_i h
  · rw [List.length_map,and_iff_right ((licensed_iff _).mp h)]
    cases x.word <;> decide
  · rw [licensed_iff] at h
    simp [h]

/-- On these two homonyms, observing the bare form cannot distinguish
the readings. The augmented form recovers the obtaining sense. -/
theorem recover (x : Input) (h : x.word = .obtain ∨ x.word = .know) :
    ("vividvān" ∈ pipeline.outputs x ↔ Admitted x) ∧
    ("vividivān" ∈ pipeline.outputs x ↔ Admitted x ∧ x.word = .obtain) := by
  change ("vividvān" ∈ (run x).map Prod.snd ↔ _) ∧
    ("vividivān" ∈ (run x).map Prod.snd ↔ _)
  rw [expand]
  split <;> rename_i g
  · have a := (licensed_iff x).mp g
    simp only [a,iff_true,true_and]
    rcases h with h|h <;> rw [h] <;> decide
  · rw [licensed_iff] at g
    simp [g]

def sample (w : Entry) (reg : Tense.Register := .bhasa) : Input :=
  ⟨w,⟨10,5,8,⟨6,some 1⟩,[]⟩,reg,.agent⟩

theorem worked :
    pipeline.outputs (sample .sit) = ["upasedivān"] ∧
    pipeline.outputs (sample .hear) = ["upaśuśruvān"] ∧
    pipeline.outputs (sample .enter .chandas) = ["viviśvān","viviśivān"] :=
  ⟨rfl,rfl,rfl⟩

theorem homonyms :
    pipeline.outputs (sample .obtain .chandas) = ["vividvān","vividivān"] ∧
    pipeline.outputs (sample .know .chandas) = ["vividvān"] ∧
    "vividivān" ∉ pipeline.outputs (sample .know .chandas) := by
  exact ⟨rfl,rfl,by decide⟩

theorem order_matters :
    permits .sit (Entry.sit.pieces.copy ++ Entry.sit.pieces.root) true = false ∧
    permits .sit (Entry.sit.pre ++ base .sit) true = false ∧
    permits .sit (base .sit) true = true ∧
    permits .sit (base .sit) false = false := by decide

theorem controls :
    run (sample .obtain) = [] ∧
    run {sample .hear with role := .object} = [] ∧
    run {sample .enter .chandas with
      time := {(sample .enter).time with more := [⟨10,some 0⟩]}} = [] ∧
    "upasedvān" ∉ pipeline.outputs (sample .sit) ∧
    "upaśuśruivān" ∉ pipeline.outputs (sample .hear) := by decide

end Panini.Whole.HymnPast
