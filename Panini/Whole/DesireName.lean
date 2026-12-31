import Panini.Certified.ActionRelations
import Panini.Certified.RootGrades
import Panini.Certified.RootReplacements
import Panini.Derivation.AbstractNouns
import Panini.Derivation.Feminine
import Panini.Whole.ObliqueGrade
import Panini.Whole.TukJoin

/-!
# What a singular oblique tells us about desiring and sacrificing

Two ordinary, unprefixed verbal entries, iṣu in desire and yaj in worship.
The input gives the denotation, conventional naming evidence, gender,
assigned external case and referent count. A named means can itself be
in the dative or locative. Its internal kāraka is a separate fact.
We follow the two instrumental examples in the commentaries, with the
naming condition of ActionRelations. No further competitor, mantra
override, Vedic inflection, pitch realization or external sandhi is in scope.

FeminineActions treats direct cases. AbstractNouns stops at the stems.
Here the marked winner itself supplies the sound change and the choice
between a live ṭāp and short i. This choice determines the number of
distinct singular obliques. Both instrument readings converge even after
the ghi/nadī choice, while the action readings remain distinguishable.
We reuse the contracted ktin bases of AbstractNouns and model the internal
short i + ch contact at ordinary close timing as in TukJoin.

* Kāśikā on yaj as means and its action exception, Nyāsa on vocalisation
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.94.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.98.htm
* Nyāsa on suppression of yak and Tattvabodhinī on instrumental iṣṭi
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.101.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.77.htm
* Kāśikā on the default feminine suffix and optional short nadī
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.6.htm
* Bālamanoramā on yāṭ before e or substituted ām, Kāśikā on the locatives
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.113.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.116.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.117.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.119.htm
-/

namespace Panini.Whole.DesireName
open Batch Certified
open ActionRelations (Tail)
open ObliqueGrade (Suffix)

inductive Root where
  | desire | worship
  deriving DecidableEq

inductive Denotation where
  | act | means | agent
  deriving DecidableEq

structure Request where
  root : Root
  sense : Denotation
  named : Bool
  row : B063.Case
  count : Nat := 1
  feminine : Bool := true

def Root.word : Root → String
  | .desire => "iṣ"
  | .worship => "yaj"

def entry (x : Request) : ActionRelations.Input :=
  {key := if x.root = .desire then "iṣu" else "yaj", sounds := x.root.word,
   gender := if x.feminine then .fem else .masc, name := x.named,
   sense := match x.sense with | .act => .action | .means => .means | .agent => .agent}

def query (x : Request) (t : Tail) : ActionRelations.Query :=
  ⟨entry x,{},x.root.word,t⟩

def desire : Tail := .add .sha .suppressYak
def worship : Tail := .add .kyap .highOnSuffix
def regular : Tail := .add .ktin .ordinary

def Eligible (x : Request) :=
  x.feminine = true ∧ (x.sense = .act ∨ x.sense = .means ∧ x.named = true)

def Domain (x : Request) :=
  Eligible x ∧ x.count = 1 ∧ (x.row = .dat ∨ x.row = .loc)

open ActionRelations in
def general (x : Request) :=
  applyOne generalKtinTest .ktin .ordinary (query x regular)

open ActionRelations in
def wants (x : Request) :=
  applyOne desireTest .sha .suppressYak (query x desire)

open ActionRelations in
def offers (x : Request) :=
  applyOne goAndSacrificeTest .kyap .highOnSuffix (query x worship)

open ActionRelations in
theorem candidates (x : Request) :
    (general x = true ↔ Eligible x) ∧
    (wants x = true ↔ x.feminine = true ∧ x.sense = .act ∧ x.root = .desire) ∧
    (offers x = true ↔ x.feminine = true ∧ x.sense = .act ∧ x.root = .worship) := by
  rw [general,wants,offers,exactGeneralKtin.iff_spec,exactDesire.iff_spec,
    exactGoAndSacrifice.iff_spec]
  cases h : x.sense <;> cases r : x.root <;>
    simp [GeneralKtinReading,DesireReading,GoAndSacrificeReading,Feminine,Ordinary,Act,
      Gives,Result,query,entry,desire,worship,regular,Eligible,h,r]

/-- First check the two exceptions against the very same verbal input.
An action thus loses ktin even though its general grant succeeds. -/
def choose (x : Request) : Option Tail :=
  if wants x then some desire
  else if offers x then some worship
  else if general x then some regular else none

def event : Root → Tail
  | .desire => desire
  | .worship => worship

def winning (x : Request) := if x.sense = .act then event x.root else regular

theorem selection (x : Request) (t : Tail) :
    choose x = some t ↔ Eligible x ∧ t = winning x := by
  obtain ⟨g,d,y⟩ := candidates x
  cases h : x.sense <;> cases r : x.root <;>
    simp [choose,g,d,y,winning,Eligible,h,r,event,eq_comm (a := t)]
  all_goals cases f : x.feminine <;> simp

theorem priority (x : Request) (h : x.feminine = true) (a : x.sense = .act) :
    general x = true ∧ choose x ≠ some regular := by
  refine ⟨(candidates x).1.mpr ⟨h,.inl a⟩,?_⟩
  rw [Ne,selection,winning,if_pos a]
  cases x.root <;> simp [event,regular,desire,worship]

/-! Marker analysis precedes the alternating root. For śa the kept
instruction must also prohibit intervening yak. -/

open Derivation.AbstractNouns in
def taught : Tail → List B008.Phone
  | .add .sha _ => [.c .sh,B008.oral .a]
  | .add .kyap _ => [ka,.c .y,B008.oral .a,pa]
  | .add .ktin _ => Derivation.AbstractNouns.taught .ktin
  | _ => []

def lost (t : Tail) :=
  (B008.analyse (.affix false false) (taught t)).flatMap B008.Piece.lost

def residue (t : Tail) := B008.surface (.affix false false) (taught t)

def chSite (t : Tail) : RootGrades.Marked :=
  {root := .ishU, affix := .other (if (lost t).contains (.c .sh) then some 'S' else none),
   result := ['i','C']}

def ijSite (t : Tail) : RootReplacements.Site :=
  ⟨{root := .yaj, suffix := .other,
    it := if (lost t).contains Derivation.AbstractNouns.ka then [.k] else []},⟨[],.i,[.j]⟩⟩

open RootReplacements in
def vocalizes (t : Tail) := applyRoot .first firstTrigger (ijSite t)

-- connects: Panini.Certified.RootGrades | Panini.Certified.RootReplacements | markers | The selected recitation licenses ch only on the śit side and kit vocalisation only on the other side.
theorem markers (t : Tail) :
    (RootGrades.chRun (chSite t) = true ↔ B008.Phone.c .sh ∈ lost t) ∧
    (vocalizes t = true ↔ Derivation.AbstractNouns.ka ∈ lost t) := by
  rw [RootGrades.exactCh.iff_spec,vocalizes,RootReplacements.exactFirst.iff_spec]
  simp [RootGrades.FinalCh,RootGrades.ShMarked,chSite,RootReplacements.FirstLaw,
    RootReplacements.Result,RootReplacements.reading,ijSite,List.contains_iff_mem]
  <;> split <;> simp_all

def contact : TukJoin.Site := ⟨.plain ⟨[],.p .i⟩,.ch,[],false,2,0,6,9⟩

/-- The front excludes the inflectional final vowel. The two constructors
record whether that vowel comes from ṭāp or ktin. -/
inductive Stem where
  | ap (front : String)
  | short (front : String)
  deriving DecidableEq

def extend (front : String) : Option Stem :=
  let w := front ++ "a"
  if Feminines.run Feminines.regularA ⟨{word := w},w,.tap⟩ then some (.ap front)
  else none

theorem extend_eq (b : String) : extend b = some (.ap b) := by
  have h : Feminines.run Feminines.regularA
      ⟨{word := b ++ "a"},b ++ "a",.tap⟩ = true :=
    (Feminines.exactTap.iff_spec _).mpr
      ⟨⟨rfl,rfl⟩,.inr ⟨b.data,rfl⟩,rfl⟩
  exact if_pos h

def build (r : Root) (t : Tail) : Option Stem := do
  match residue t with
  | [.v .a _ false] =>
    guard (r = .desire ∧ t = desire)
    guard (RootGrades.chRun (chSite t))
    let front ← (TukJoin.words contact).head?
    extend front
  | [.c .y,.v .a _ false] =>
    guard (r = .worship ∧ t = worship)
    guard (vocalizes t)
    let [.vow .i,.con .j] := (ijSite t).out.text | none
    extend ("ij" ++ "y")
  | [.c (.stop .dental .voiceless),.v .i _ false] =>
    guard (t = regular)
    guard (r ≠ .worship ∨ vocalizes t = true)
    let w ← Derivation.AbstractNouns.ti r.word
    guard (w.data.getLast? = some 'i')
    return .short (String.mk w.data.dropLast)
  | _ => none

def actionFront : Root → String
  | .desire => "icch"
  | .worship => "ijy"

def expected (x : Request) : Stem :=
  if x.sense = .act then .ap (actionFront x.root) else .short "iṣṭ"

-- connects: Panini.Certified.RootGrades | Panini.Whole.TukJoin | event_stem | Suppressed yak leaves a śit neighbour. The new ch after short i gives the cch cluster before feminine extension.
theorem event_stem (r : Root) :
    build r (event r) = some (.ap (actionFront r)) := by
  have d := (markers desire).1.mpr (by decide)
  have y := (markers worship).2.mpr (by decide)
  have a : residue desire = [B008.oral .a] := rfl
  have b : residue worship = [.c .y,B008.oral .a] := rfl
  have c : TukJoin.words contact = ["icch"] := rfl
  have j : (ijSite worship).out.text = [.vow .i,.con .j] := rfl
  cases r <;> simp [build,event,actionFront,a,b,c,d,y,j,guard,B008.oral,extend_eq]

theorem means_stem (r : Root) : build r regular = some (.short "iṣṭ") := by
  have a : residue regular = [Derivation.AbstractNouns.ta,B008.oral .i] := rfl
  have y := (markers regular).2.mpr (by decide)
  have w : Derivation.AbstractNouns.ti r.word = some "iṣṭi" := by
    have h := Derivation.AbstractNouns.beyond_events
    cases r
    · exact h.1
    · exact h.2.1.trans h.1
  simp only [build,a,Derivation.AbstractNouns.ta,B008.oral,y,w,or_true,guard]
  rfl

theorem constructed (x : Request) :
    build x.root (winning x) = some (expected x) := by
  unfold winning expected
  split
  · exact event_stem _
  · exact means_stem _

/-! Admission to the singular obliques. -/

def ending (x : Request) : Option Suffix :=
  if Nominal.acceptsNumber x.row x.count .sg then
    ObliqueGrade.parse (B063.sup x.row .sg) else none

theorem ending_iff (x : Request) (s : Suffix) :
    ending x = some s ↔ x.count = 1 ∧ x.row = s.row := by
  simp [ending,Nominal.number_iff,Nominal.Numbered,ObliqueGrade.parsed]

structure Port where
  stem : Stem
  suffix : Suffix
  deriving DecidableEq

def prepare (x : Request) : Option (Tail × Port) := do
  let t ← choose x
  let b ← build x.root t
  let s ← ending x
  return (t,⟨b,s⟩)

def Initial (x : Request) (t : Tail) (p : Port) :=
  Eligible x ∧ t = winning x ∧ p.stem = expected x ∧
    x.count = 1 ∧ x.row = p.suffix.row

theorem prepared (x : Request) (t : Tail) (p : Port) :
    prepare x = some (t,p) ↔ Initial x t p := by
  rcases p with ⟨b,s⟩
  cases h : choose x with
  | none =>
    have k : ¬ Eligible x := fun g => by
      have z := (selection x (winning x)).mpr ⟨g,rfl⟩
      rw [h] at z
      contradiction
    simp [prepare,h,Initial,k]
  | some u =>
    obtain ⟨k,rfl⟩ := (selection x u).mp h
    cases a : ending x with
    | none =>
      have no : ¬ (x.count = 1 ∧ x.row = s.row) := by rw [← ending_iff,a]; simp
      simp [prepare,h,constructed,a,Initial,k,no]
    | some v =>
      have e : x.count = 1 ∧ x.row = s.row ↔ s = v := by rw [← ending_iff,a]; simp [eq_comm]
      simp [prepare,h,constructed,a,Initial,k,e,eq_comm]

def first : Pass Request Tail Port where
  accepts := Domain
  allows := Initial
  run x := (prepare x).toList
  checked x t p := by simp [Option.mem_def,prepared]
  progress x := by
    constructor
    · rintro ⟨k,n,h|h⟩
      · exact ⟨winning x,⟨expected x,.nge⟩,k,rfl,rfl,n,h⟩
      · exact ⟨winning x,⟨expected x,.ngi⟩,k,rfl,rfl,n,h⟩
    · rintro ⟨t,p,k,_,_,n,h⟩
      exact ⟨k,n,by rw [h]; cases p.suffix <;> simp [ObliqueGrade.Suffix.row]⟩

/-! ṭāp keeps ā before the y of the augment. Its second ā meets
either the residual e of ṅe or the first ā of the locative substitute. -/

open VowelStrength in
def tapSite (s : Suffix) (e : Edit) : Query :=
  {last := .aa, history := .ap, gender := .feminine, proposed := e,
   ending := match s with | .nge => .sg .other | .ngi => .sg .ngi,
   markers := if Bases.ngit (.sup s.index) then [.«ṅ»] else [],
   right := [s.body.radical]}

open VowelStrength in
theorem edits (s : Suffix) :
    augmentAp (tapSite s (prepose .yat)) = true ∧
    (locAm (tapSite s (replace .amLong)) = true ↔ s = .ngi) := by
  rw [exactApAugment.iff_spec,exactLocAm.iff_spec]
  have m : Bases.ngit (.sup s.index) = true :=
    (Bases.ngit_iff _).mpr (ObliqueGrade.marked s)
  cases s <;> simp [augmentApSpec,locAmSpec,NgitSup,Sup,Ap,Optionally,tapSite,
    prepose,replace,m]

open VowelStrength in
def apWord (b : String) (s : Suffix) : Option String := do
  let base := Derivation.Feminine.stem b .tap
  guard (Feminines.inflect ⟨.tap,base,s.row,.sg,base,B063.sup s.row .sg⟩)
  guard (augmentAp (tapSite s (prepose .yat)))
  if locAm (tapSite s (replace .amLong)) then
    guard (Sandhi.homogeneous ⟨Sandhi.aa,Sandhi.aa,true,[Sandhi.aa]⟩)
    return base ++ "yām"
  else
    guard (Sandhi.elevated ⟨Sandhi.aa,.ordinary s.body,true,[Sandhi.basic .ai]⟩)
    return base ++ "yai"

def apEnd : Suffix → String
  | .nge => "āyai"
  | .ngi => "āyām"

-- connects: Panini.Certified.VowelStrength | Panini.Certified.Sandhi | ap_word | Replacing ṅi by ām before the internal contact switches the end of yāṭ from vṛddhi to homogeneous merger.
theorem ap_word (b : String) (s : Suffix) :
    apWord b s = some (b ++ apEnd s) := by
  have inf (w : String) :
      Feminines.inflect ⟨.tap,w,s.row,.sg,w,B063.sup s.row .sg⟩ = true :=
    (Feminines.exactSup.iff_spec _).mpr ⟨.inr (.inr (.inl rfl)),rfl⟩
  have v : Sandhi.elevated
      ⟨Sandhi.aa,Sandhi.basic .e,true,[Sandhi.basic .ai]⟩ = true := by
    rw [Sandhi.exactVrddhi.iff_spec]
    exact ⟨rfl,rfl,by unfold Sandhi.Ec; decide,.e,rfl,by decide⟩
  have h : Sandhi.homogeneous ⟨Sandhi.aa,Sandhi.aa,true,[Sandhi.aa]⟩ = true :=
    (Sandhi.exactHomogeneous.iff_spec _).mpr
      ⟨rfl,Sandhi.aa,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,rfl⟩
  unfold Sandhi.basic at v
  obtain ⟨a,l⟩ := edits s
  cases s <;>
    simp [apWord,inf,a,l,h,v,guard,apEnd,Derivation.Feminine.stem_eq,
      Derivation.Feminine.endingVowel,ObliqueGrade.Suffix.body,Sandhi.basic,
      String.append_assoc]

def short (b : String) (s : Suffix) : ObliqueGrade.Request :=
  ⟨b,.i,true,s.row,1⟩

def deliver : Port → List String
  | ⟨.ap b,s⟩ => (apWord b s).toList
  | ⟨.short b,s⟩ => ObliqueGrade.grammar.outputs (short b s)

def Valid : Port → Prop
  | ⟨.ap _,_⟩ => True
  | ⟨.short b,s⟩ => ObliqueGrade.Ordinary (short b s)

def Final : Port → String → Prop
  | ⟨.ap b,s⟩,w => w = b ++ apEnd s
  | ⟨.short b,s⟩,w => ObliqueGrade.Surface (short b s) w

theorem delivered (p : Port) (w : String) : w ∈ deliver p ↔ Final p w := by
  rcases p with ⟨b,s⟩
  cases b with
  | ap b => simp [deliver,ap_word,Final]
  | short b => exact ObliqueGrade.complete _ w

def last : Pass Port Unit String where
  accepts := Valid
  allows p _ w := Final p w
  run p := (deliver p).map (fun w => ((),w))
  checked p t w := by cases t; simp [delivered]
  progress p := by
    rcases p with ⟨b,s⟩
    cases b with
    | ap b => exact iff_of_true trivial ⟨(),_,rfl⟩
    | short b =>
      constructor
      · exact fun h => ⟨(),_,s,rfl,rfl,h,.inl rfl⟩
      · rintro ⟨_,_,_,_,_,o,_⟩
        exact o

theorem safe : first.Feeds last := by
  intro x t p h
  change Initial x t p at h
  rcases p with ⟨b,s⟩
  obtain ⟨_,_,e,_,_⟩ := h
  change b = expected x at e
  subst b
  change Valid _
  unfold expected
  split
  · trivial
  · cases s <;> unfold Valid short ObliqueGrade.Ordinary <;> decide

def grammar := first.chain last safe

theorem continues {x t p} (h : prepare x = some (t,p)) :
    ∃ w, ((t,p,()),w) ∈ grammar.run x := by
  obtain ⟨u,w,g⟩ := first.continues last safe
    ((first.checked x t p).mpr ((prepared x t p).mp h))
  exact ⟨w,g⟩

theorem progress (x : Request) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

/-- Independent continuations of each semantic reading. -/
def Surface (x : Request) (w : String) :=
  x.feminine = true ∧ x.count = 1 ∧
  ((x.sense = .act ∧
     ((x.row = .dat ∧ w = actionFront x.root ++ "āyai") ∨
      (x.row = .loc ∧ w = actionFront x.root ++ "āyām"))) ∨
   (x.sense = .means ∧ x.named = true ∧
     ((x.row = .dat ∧ (w = "iṣṭaye" ∨ w = "iṣṭyai")) ∨
      (x.row = .loc ∧ (w = "iṣṭau" ∨ w = "iṣṭyām")))))

def forms (x : Request) (s : Suffix) : List String :=
  if x.sense = .act then [actionFront x.root ++ apEnd s]
  else match s with
  | .nge => ["iṣṭaye","iṣṭyai"]
  | .ngi => ["iṣṭau","iṣṭyām"]

theorem realized (x : Request) (s : Suffix) :
    deliver ⟨expected x,s⟩ = forms x s := by
  unfold expected forms
  split
  · simp [deliver,ap_word]
  · have o : ObliqueGrade.Ordinary (short "iṣṭ" s) := by
      cases s <;> unfold short ObliqueGrade.Ordinary <;> decide
    rw [deliver,ObliqueGrade.forms _ s o rfl rfl]
    cases s <;> rfl

-- connects: Panini.Certified.ActionRelations | Panini.Whole.ObliqueGrade | outputs | The ktin instrument has both oblique designations. The action exceptions yield one āp word each.
theorem outputs (x : Request) (s : Suffix)
    (h : Eligible x) (n : x.count = 1) (c : x.row = s.row) :
    grammar.outputs x = forms x s := by
  have e := (prepared x (winning x) ⟨expected x,s⟩).mpr ⟨h,rfl,rfl,n,c⟩
  rw [grammar,Pass.outputs_chain]
  simp [Pass.outputs,first,e,last,Function.comp_def,realized]

theorem rejected (x : Request) (h : ¬ Domain x) : grammar.outputs x = [] := by
  have no : grammar.run x = [] := by
    exact Classical.byContradiction fun k => h ((progress x).mp k)
  simp [Pass.outputs,no]

-- connects: Panini.Certified.ActionRelations | Panini.Whole.ObliqueGrade | sound_complete | For every request including invalid case and number the ordinary action and named means readings yield exactly the specified words.
theorem sound_complete (x : Request) (w : String) :
    w ∈ grammar.outputs x ↔ Surface x w := by
  by_cases h : Domain x
  · obtain ⟨⟨f,g⟩,n,c⟩ := h
    have k : Eligible x := ⟨f,g⟩
    rcases c with c|c
    · rw [outputs x .nge k n c]
      rcases g with a|⟨a,u⟩ <;>
        simp_all [forms,apEnd,Surface]
    · rw [outputs x .ngi k n c]
      rcases g with a|⟨a,u⟩ <;>
        simp_all [forms,apEnd,Surface]
  · rw [rejected x h]
    refine iff_of_false (by simp) ?_
    rintro ⟨f,n,⟨a,⟨d,_⟩|⟨l,_⟩⟩|⟨a,u,⟨d,_⟩|⟨l,_⟩⟩⟩
    · exact h ⟨⟨f,.inl a⟩,n,.inl d⟩
    · exact h ⟨⟨f,.inl a⟩,n,.inr l⟩
    · exact h ⟨⟨f,.inr ⟨a,u⟩⟩,n,.inl d⟩
    · exact h ⟨⟨f,.inr ⟨a,u⟩⟩,n,.inr l⟩

/-- Both passes are total and acyclic. Only a single suffix survives,
and at most two downstream histories can be produced. -/
theorem bound (x : Request) : (grammar.run x).length ≤ 2 := by
  rw [← List.length_map (f := Prod.snd),← Pass.outputs]
  by_cases h : Domain x
  · obtain ⟨k,n,c|c⟩ := h
    · rw [outputs x .nge k n c]
      unfold forms
      split <;> simp
    · rw [outputs x .ngi k n c]
      unfold forms
      split <;> simp
  · rw [rejected x h]
    decide

/-- In either cell, two different roots under the same eligible reading
share a form exactly for the instrumental meaning. -/
theorem convergence (u : Denotation) (k : Bool) (s : Suffix) :
    (∃ w, w ∈ grammar.outputs {root := .desire,sense := u,named := k,row := s.row} ∧
          w ∈ grammar.outputs {root := .worship,sense := u,named := k,row := s.row}) ↔
    u = .means ∧ k = true := by
  simp only [sound_complete]
  cases s <;> cases u <;> cases k <;>
    simp [Surface,ObliqueGrade.Suffix.row,actionFront] <;> decide

theorem examples :
    grammar.outputs ⟨.desire,.act,false,.dat,1,true⟩ = ["icchāyai"] ∧
    grammar.outputs ⟨.worship,.act,false,.loc,1,true⟩ = ["ijyāyām"] ∧
    grammar.outputs ⟨.desire,.means,true,.dat,1,true⟩ = ["iṣṭaye","iṣṭyai"] ∧
    grammar.outputs ⟨.worship,.means,true,.loc,1,true⟩ = ["iṣṭau","iṣṭyām"] := by
  decide +kernel

theorem controls :
    grammar.outputs ⟨.desire,.means,false,.dat,1,true⟩ = [] ∧
    grammar.outputs ⟨.worship,.agent,true,.loc,1,true⟩ = [] ∧
    grammar.outputs ⟨.desire,.act,false,.dat,2,true⟩ = [] ∧
    grammar.outputs ⟨.desire,.act,false,.gen,1,true⟩ = [] ∧
    grammar.outputs ⟨.desire,.act,false,.dat,1,false⟩ = [] ∧
    "iṣṭyai" ∉ grammar.outputs ⟨.desire,.act,false,.dat,1,true⟩ ∧
    "ijyāyām" ∉ grammar.outputs ⟨.worship,.means,true,.loc,1,true⟩ := by
  decide +kernel

end Panini.Whole.DesireName
