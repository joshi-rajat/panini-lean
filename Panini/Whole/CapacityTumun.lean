import Panini.Whole.Pass
import Panini.Whole.BhujGrade
import Panini.Certified.Obligation
import Panini.Certified.Quantity

/-!
# Two roads to the same infinitive

The input is a finite set of possible upapada analyses (represented by a
list, possibly with duplicates) with links to action occurrences. The
caller supplies those links, verbal identities, existential readings and
both semantic features of 3.4.66. Only 3.4.65–66 are searched. A negative
answer leaves other tumun sources open. The program retains one path per
licensing sūtra, even if several analyses support it. A surface query
coalesces these paths. There is no priority claim between identical grants.

The selection lemma works for arbitrary verbal addresses and prefix lists.
The two-stage word grammar specializes to unprefixed bhuj of eating and
pac of cooking in an external dictionary. It produces unaccented isolated
forms before external sandhi. A case ending is tested for luk if presented,
without licensing the separate introduction of every case on an avyaya.
We use ordinary non-Vedic iṭ and grade, without additional transferred
markers or lexical overrides. No derivation of the governor is attempted.

Kāśikā 3.4.65–66 gives śaknoti bhoktum, asti bhoktum, alaṃ bhoktum
and the distinction between enough capacity, prohibition and abundance.
Follow the reading of Padamañjarī used in Certified.Absolutives for asti.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
* https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः

Dhātupāṭha 7.17 and 1.1151, AVG on bhoktum under 3.3.158 (only the
post-selection morphology is shared), Kāśikā on paktum under 8.2.30,
and the m-final and sup rules 1.1.39 and 2.4.82:
* https://thevyasa.in/dhatupatha/
* https://avg-sanskrit.org/documents/सूत्र-सूचिः-part-iii/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
-/

namespace Panini.Whole.CapacityTumun
open Batch Certified Derivation Grammar
open Absolutives (Predicate Verb Piece Sense ReadingOfAlam Degree)
open B008 (Phone oral)

inductive Grant where
  | governor | sufficient
  deriving DecidableEq, Repr

structure Link where
  target : Nat
  head : Predicate
  existential : Bool := false
  reading : ReadingOfAlam := .other
  degree : Degree := .unspecified

structure Frame where
  event : Nat
  base : Verb
  links : List Link
  sense : Sense := .action

/-- A single analysis has to furnish both semantic features. -/
def Reason (h : Link) : Grant → Prop
  | .governor => ∃ v, h.head = .verb v ∧
      (v.key ∈ Absolutives.ten ∨ h.existential = true)
  | .sufficient => h.reading = .capability ∧ h.degree = .enough

def Ground (f : Frame) (r : Grant) :=
  ∃ h ∈ f.links, h.target = f.event ∧ Reason h r ∧ f.sense = .action

def trial (f : Frame) (h : Link) : Absolutives.Infinitive :=
  ⟨⟨f.base, f.sense, Absolutives.attach f.base .tumun⟩,
    h.head, h.existential, h.reading, h.degree⟩

def test (f : Frame) (h : Link) (r : Grant) :=
  h.target == f.event &&
    match r with
    | .governor => Absolutives.verbAllows (trial f h)
    | .sufficient => Absolutives.sufficient (trial f h)

theorem test_iff (f : Frame) (h : Link) (r : Grant) :
    test f h r = true ↔ h.target = f.event ∧ Reason h r ∧ f.sense = .action := by
  cases r <;> cases hh : h.head <;>
    simp [test,hh, Absolutives.exactInfinitive.iff_spec, Absolutives.exactSufficient.iff_spec,
      Absolutives.InfinitiveSpec, Absolutives.SufficientSpec, Absolutives.Takes,
      trial, Absolutives.attach, Reason, Absolutives.ten, exists_and_right,
      or_assoc, and_assoc]

def support (f : Frame) :=
  [Grant.governor,.sufficient].filter fun r => f.links.any fun h => test f h r

theorem support_iff (f : Frame) (r : Grant) :
    r ∈ support f ↔ Ground f r := by
  have m : r ∈ [Grant.governor,.sufficient] := by cases r <;> simp
  simp only [support,List.mem_filter,m,true_and,List.any_eq_true,test_iff,Ground]

theorem overlap (f : Frame) :
    support f = [.governor,.sufficient] ↔ Ground f .governor ∧ Ground f .sufficient := by
  constructor
  · intro h
    simp [← support_iff,h]
  · rintro ⟨p,q⟩
    have a := (List.mem_filter.mp ((support_iff ..).mpr p)).2
    have b := (List.mem_filter.mp ((support_iff ..).mpr q)).2
    simp [support,a,b]

/-! ## Dictionary and preservation of the marked record -/

inductive Action where
  | eat | cook
  deriving DecidableEq, Repr

/-- The accent on the deleted a of 7.17 follows the udāttetaḥ group
declaration. The surviving u is low. Only the latter conditions iṭ. -/
def eatNote : Phone := Bhuj.note

def entry : Action → ItMarkers.Lexeme
  | .eat => Bhuj.entry .eat
  | .cook => Nitya.entry .cook

def address (a : Action) : Verb :=
  {key := .other, index := if a = .eat then 717 else 1151}

structure Request where
  book : Bhuj.Book
  act : Action
  event : Nat
  links : List Link
  sense : Sense := .action

def scene (x : Request) : Frame := ⟨x.event,address x.act,x.links,x.sense⟩
def row (x : Request) := if x.act = .eat then x.book.rudhadi else x.book.bhvadi

structure Record where
  act : Action
  grant : Grant
  pieces : List Piece
  deriving DecidableEq

def Intact (s : Record) :=
  s.pieces = [.dhatu .other (address s.act).index,.krt .tumun]

def mark (a : Action) (r : Grant) : Record :=
  ⟨a,r,Absolutives.attach (address a) .tumun⟩

theorem mark_iff (a : Action) (r : Grant) (s : Record) :
    s = mark a r ↔ s.act = a ∧ s.grant = r ∧ Intact s := by
  rcases s with ⟨b,g,ps⟩
  simp [mark, Intact, Absolutives.attach, address]
  rintro rfl _
  rfl

def Listed (x : Request) := entry x.act ∈ row x

def Issued (x : Request) (r : Grant) (s : Record) :=
  Listed x ∧ Ground (scene x) r ∧ s.act = x.act ∧ s.grant = r ∧ Intact s

def issue (x : Request) :=
  if Bhuj.listed (row x) (entry x.act) then
    (support (scene x)).map fun r => (r,mark x.act r)
  else []

theorem issue_iff (x : Request) (r : Grant) (s : Record) :
    (r,s) ∈ issue x ↔ Issued x r s := by
  simp only [issue,Issued,Listed,Bhuj.root]
  split
  · rename_i h
    simp only [h,true_and,List.mem_map,Prod.mk.injEq,support_iff]
    constructor
    · rintro ⟨_,g,rfl,e⟩
      exact ⟨g,(mark_iff ..).mp e.symm⟩
    · rintro ⟨g,k⟩
      exact ⟨_,g,rfl,((mark_iff ..).mpr k).symm⟩
  · rename_i h
    simp [h]

def Eligible (x : Request) := Listed x ∧ ∃ r, Ground (scene x) r

def selection : Pass Request Grant Record where
  accepts := Eligible
  allows := Issued
  run := issue
  checked := issue_iff
  progress x := by
    constructor
    · rintro ⟨l,r,g⟩
      exact ⟨r,mark x.act r,l,g,(mark_iff ..).mp rfl⟩
    · rintro ⟨r,_,l,g,_⟩
      exact ⟨l,r,g⟩

/-! ## From tumu̐n to the m-final kṛt -/

def dentalN : Phone := .c (.stop .dental .nasal)
def citation : List Phone := [Eti.t,oral .u,Bhuj.ma,Bhuj.nasalU,dentalN]
def analysis := Markers.parse (.affix false false) citation
def visible := Markers.spell (Markers.audible analysis)
def signs := analysis.filterMap fun e => match e with
  | .nasal .u _ => some 'u'
  | .finalIt (.stop .dental .nasal) => some 'n'
  | _ => none

def position (i : Nat) (p : Phone) : ItMarkers.Site :=
  {domain := .affix false false,text := citation,pos := i,span := [p]}

def loss : ItMarkers.Deletion :=
  ⟨[.sound Eti.t,.sound (oral .u),.sound Bhuj.ma,.it Bhuj.nasalU [],.it dentalN []],
    Markers.audible analysis⟩

def suffixClass : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,markers := signs,out := [.ardhadhatuka]}

def MarkedSuffix :=
  ItMarkers.nasalSpec (position 3 Bhuj.nasalU) ∧ ItMarkers.finalSpec (position 4 dentalN) ∧
  Markers.source analysis = citation ∧ ItMarkers.deletionSpec loss ∧ signs = ['u','n'] ∧
  visible = "tum" ∧ Absolutives.RemainderSpec suffixClass

theorem suffix_read : MarkedSuffix :=
  ⟨(ItMarkers.exactNasal.iff_spec _).mp rfl,(ItMarkers.exactFinal.iff_spec _).mp rfl,
    rfl,(ItMarkers.exactDeletion.iff_spec _).mp rfl,rfl,rfl,
    (Absolutives.exactRemainder.iff_spec _).mp rfl⟩

def affix (r : Grant) : Obligation.Affix :=
  ⟨"tumun",⟨3,4,if r = .governor then 65 else 66⟩,false⟩

/-- In the surviving exponent only, IAST and SLP1 coincide. -/
def suffixSounds := visible.toList.filterMap Phonemes.readSound?

def layers (r : Grant) : List PronounScope.Layer :=
  if Obligation.isKrt (affix r) then [.primary (.other suffixSounds)] else []

def nominal (s : Record) : Quantity.Expression :=
  ⟨⟨[],[]⟩,(address s.act).index,
    .terminal (if Obligation.isKrt (affix s.grant) then .krt else .other)⟩

def adjacent (r : Grant) (v : RootChanges.GrCase) (n : RootChanges.Number) :
    RootChanges.Boundary :=
  ⟨if PronounScope.via .byFinal (layers r) then .otherAvyaya else .other,false,.sup v n,.luk⟩

def Invariant (s : Record) :=
  Obligation.Krt (affix s.grant) ∧ Quantity.stem (nominal s) ∧
  suffixSounds = [.t,.u,.m] ∧ PronounScope.finalSpec (layers s.grant) ∧
  ¬ PronounScope.identitySpec (layers s.grant) ∧
  ∀ v n, RootChanges.avyayaSpec (adjacent s.grant v n)

-- connects: Panini.Certified.PronounScope | Panini.Certified.RootChanges | indeclinable | The m surviving deletion, under either verbal rule, licenses luk of any adjacent sup.
theorem indeclinable (s : Record) : Invariant s := by
  rcases s with ⟨a,r,ps⟩
  refine ⟨(Obligation.isKrt_iff _).mp ?_,(Quantity.exactExtendedStem.iff_spec _).mp ?_,
    rfl,(PronounScope.exactKrtFinal.iff_spec _).mp ?_,?_,
    fun v n => (RootChanges.exactAvyaya.iff_spec _).mp ?_⟩
  · cases r <;> rfl
  · cases r <;> rfl
  · cases r <;> rfl
  · rw [← PronounScope.exactKrtIdentity.iff_spec]
    cases r <;> exact Bool.false_ne_true
  · cases r <;> rfl

/-! ## Reading the root and resolving the live iṭ proposal -/

def rootLog (a : Action) := Markers.parse .root (entry a).citation
def baseText (a : Action) := Markers.spell (Markers.audible (rootLog a))
def plain : Action → List Char
  | .eat => Bhuj.shape .eat
  | .cook => ['p','a','c']

def RootEvidence (a : Action) :=
  Markers.source (rootLog a) = (entry a).citation ∧
  Phonemes.slpToIAST? (String.mk (plain a)) = some (baseText a) ∧
  match a with
  | .eat =>
    ItMarkers.nasalSpec {domain := .root,text := (entry .eat).citation,pos := 3,span := [eatNote]} ∧
    ItMarkers.deletionSpec
      ⟨(Bhuj.host .eat).map ItMarkers.Block.sound ++ [.it eatNote []],
        Markers.audible (rootLog .eat)⟩
  | .cook => Nitya.Parsed .cook

theorem root_read (a : Action) : RootEvidence a := by
  cases a
  · exact ⟨rfl,rfl,(ItMarkers.exactNasal.iff_spec _).mp rfl,
      (ItMarkers.exactDeletion.iff_spec _).mp rfl⟩
  · exact ⟨rfl,rfl,Nitya.parsed .cook⟩

def ardha := Absolutives.assigns suffixClass .ardhadhatuka

def proposal (a : Action) : AugmentChoices.Query :=
  {root := String.mk (plain a),onset := visible.toList.headD ' ',tail := visible.toList.tail,
   out := 'i' :: visible.toList,category := if ardha then .ardha else .other}

def lowCitation : List Phone → Option AugmentBans.Citation
  | [.c p,.v .a .anudatta false,.c q] =>
      some ⟨[.c (Markers.letter p)],.a,[Markers.letter q],.low⟩
  | ps => Bhuj.lexical ps

def veto (a : Action) : AugmentBans.Query :=
  AugmentBans.trial
    {root := .lex (entry a).entry,host := baseText a,affix := .krt "tumun",
     suffix := visible,kit := signs.contains 'k',
     citation := lowCitation (Markers.audible (rootLog a))}

def insertIt (a : Action) :=
  AugmentChoices.defaultRun (proposal a) && !AugmentBans.run AugmentBans.low (veto a)

def exponent (a : Action) := if insertIt a then (proposal a).out else visible.toList

def Bare (a : Action) :=
  RootEvidence a ∧ AugmentChoices.DefaultIt (proposal a) ∧ AugmentBans.Low (veto a) ∧
  insertIt a = false ∧ exponent a = ['t','u','m']

theorem unaugmented (a : Action) : Bare a := by
  refine ⟨root_read a,(AugmentChoices.exactDefault.iff_spec _).mp ?_,
    (AugmentBans.exactLow.iff_spec _).mp ?_,?_,?_⟩
  all_goals cases a <;> rfl

/-! ## A relational account of every audible intermediate -/

def following (a : Action) : VerbAlternation.Suffix :=
  {cls := if ardha then .ardha else .other, text := exponent a,
   marks := if signs.contains 'k' then [.k] else []}

def grading (a : Action) (ys : List Char) : VerbAlternation.Site :=
  match a with
  | .eat => {left := ['B'],trial := 'u',right := ['j'],a := following a,out := ys}
  | .cook => {left := ['p'],trial := 'a',right := ['c'],a := following a,out := ys}

def GradePath (a : Action) (ys : List Char) :=
  VerbAlternation.Internal (grading a ys) ∨
  (¬ ∃ zs, VerbAlternation.Internal (grading a zs)) ∧ ys = plain a

def grade (a : Action) :=
  B175.regular (plain a) .simple
    {kind := if ardha then .ardha else .other,first := (exponent a).headD ' ',
     rest := (exponent a).tail,mark := if signs.contains 'k' then .kit else .free}

theorem grade_iff (a : Action) (ys : List Char) :
    GradePath a ys ↔ ys = grade a := by
  cases a with
  | eat =>
    have h : ∀ zs, VerbAlternation.Internal (grading .eat zs) ↔ zs = grade .eat := by
      intro zs
      rw [← VerbAlternation.exactInternal.iff_spec]
      change (true && (true && (zs == ['B','o','j']))) = true ↔ zs = ['B','o','j']
      simp
    simp [GradePath,h]
  | cook =>
    have h : ∀ zs, ¬ VerbAlternation.Internal (grading .cook zs) := by
      intro zs
      rw [← VerbAlternation.exactInternal.iff_spec]
      exact Bool.false_ne_true
    have k : grade .cook = plain .cook := rfl
    simp [GradePath,h,k]

def contact (a : Action) (src dest : Sound) : ConsonantChoice.Contact :=
  {x := src,right := (exponent a).filterMap Phonemes.readSound?,padaEnd := false,
   root := some (baseText a),out := dest}

structure Trace where
  graded : List Char
  last : Sound
  velar : Sound
  finalStop : Sound
  deriving DecidableEq

def Spells (a : Action) (t : Trace) (w : String) :=
  GradePath a t.graded ∧
  t.graded.getLast?.bind Phonemes.readSound? = some t.last ∧
  ¬ ConsonantChoice.TurnSpec (contact a t.last .«ṣ») ∧
  ConsonantChoice.CuSpec (contact a t.last t.velar) ∧
  ConsonantChoice.HardContactSpec (contact a t.velar t.finalStop) ∧
  Phonemes.slpToIAST? (String.mk (t.graded.dropLast ++ [B175.code t.finalStop] ++
    ['t','u','m'])) = some w

/-- Exactness will require arbitrary proposed intermediates to agree,
including the g of bhoj → bhog before its loss of voicing. -/
theorem trace_unique {a : Action} {u v : Trace} {w z : String}
    (p : Spells a u w) (q : Spells a v z) : u = v ∧ w = z := by
  rcases u with ⟨xs,pal,mid,stop⟩
  rcases v with ⟨ys,pal',mid',stop'⟩
  simp only [Spells,grade_iff] at p q
  obtain ⟨xp,cp,_,kp,dp,wp⟩ := p
  obtain ⟨yq,bq,_,gq,eq,zq⟩ := q
  subst xs
  subst ys
  have cb : pal = pal' := Option.some.inj (cp.symm.trans bq)
  subst pal'
  have kg : mid = mid' := Option.some.inj
    (((ConsonantChoice.velarize_iff pal mid).mpr kp.2).symm.trans
      ((ConsonantChoice.velarize_iff pal mid').mpr gq.2))
  subst mid'
  have de : stop = stop' := Option.some.inj
    (((ConsonantChoice.car_iff mid stop).mpr dp.2).symm.trans
      ((ConsonantChoice.car_iff mid stop').mpr eq.2))
  subst stop'
  exact ⟨rfl,Option.some.inj (wp.symm.trans zq)⟩

/-- The input determines the last radical through the actual graded
string. Operations at the right edge use the post-iṭ context. -/
def pronounce (a : Action) : Option (Trace × String) := do
  let ys := grade a
  let pal ← ys.getLast?.bind Phonemes.readSound?
  guard (!ConsonantChoice.turn (contact a pal .«ṣ»))
  let mid' ← ConsonantChoice.velarize pal
  guard (ConsonantChoice.cu (contact a pal mid'))
  let mid ← ConsonantChoice.car mid'
  guard (ConsonantChoice.hardContact (contact a mid' mid))
  let w ← Phonemes.slpToIAST? (String.mk (ys.dropLast ++ [B175.code mid] ++ exponent a))
  return (⟨ys,pal,mid',mid⟩,w)

def route : Action → Trace
  | .eat => ⟨['B','o','j'],.j,.g,.k⟩
  | .cook => ⟨['p','a','c'],.c,.k,.k⟩

def spelling : Action → String
  | .eat => "bhoktum"
  | .cook => "paktum"

theorem traversed (a : Action) :
    pronounce a = some (route a,spelling a) ∧ Spells a (route a) (spelling a) := by
  refine ⟨?_,(grade_iff ..).mpr ?_,?_,?_,
    (ConsonantChoice.exactCu.iff_spec _).mp ?_,
    (ConsonantChoice.exactHard.iff_spec _).mp ?_,?_⟩
  all_goals first
    | solve | cases a <;> rfl
    | rw [← ConsonantChoice.exactTurn.iff_spec]
      cases a <;> exact Bool.false_ne_true

theorem pronounce_iff (a : Action) (t : Trace) (w : String) :
    pronounce a = some (t,w) ↔ Spells a t w := by
  obtain ⟨p,q⟩ := traversed a
  rw [p,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact q
  · exact trace_unique q

/-! ## Composition, deduplication and finite bounds

Support scans two possibilities, each by structural recursion on the
list of links. Dictionary lookup, marker analysis and spelling are finite
list operations. The two passes are acyclic. Realization emits at most
one word per source and the word-only interface emits at most one total.
-/

def checkRecord (s : Record) :=
  s.pieces == Absolutives.attach (address s.act) .tumun &&
  Quantity.extended (nominal s) &&
  RootChanges.avyayaBase (adjacent s.grant .first .sg)

theorem check_iff (s : Record) : checkRecord s = true ↔ Intact s := by
  have k := (indeclinable s).2.1
  have l := (indeclinable s).2.2.2.2.2 .first .sg
  simp only [checkRecord,Bool.and_eq_true,beq_iff_eq,Quantity.exactExtendedStem.iff_spec,
    RootChanges.exactAvyaya.iff_spec,k,l,and_true]
  rfl

def finish (s : Record) : List (Trace × String) :=
  if checkRecord s then (pronounce s.act).toList else []

def Finished (s : Record) (t : Trace) (w : String) :=
  Intact s ∧ MarkedSuffix ∧ Invariant s ∧ Bare s.act ∧ Spells s.act t w

theorem finish_iff (s : Record) (t : Trace) (w : String) :
    (t,w) ∈ finish s ↔ Finished s t w := by
  by_cases h : checkRecord s = true <;>
    simp [finish,Finished,← check_iff,h,suffix_read,indeclinable,unaugmented,pronounce_iff]

def realization : Pass Record Trace String where
  accepts := Intact
  allows := Finished
  run := finish
  checked := finish_iff
  progress s := by
    constructor
    · intro h
      exact ⟨_,_,h,suffix_read,indeclinable s,unaugmented s.act,(traversed s.act).2⟩
    · rintro ⟨_,_,h,_⟩
      exact h

theorem feeds : selection.Feeds realization := fun _ _ _ h => h.2.2.2.2

def grammar := selection.chain realization feeds

-- connects: Panini.Certified.Absolutives | Panini.Whole.BhujGrade | derivations | Resolve both upapada grants, preserve marked tumun, discharge the iṭ veto, and derive the uninflected word.
theorem derivations (x : Request) (r : Grant) (s : Record) (t : Trace) (w : String) :
    ((r,s,t),w) ∈ grammar.run x ↔ Issued x r s ∧ Finished s t w :=
  grammar.checked x (r,s,t) w

theorem licenses (x : Request) (r : Grant) (w : String) :
    (∃ s t, ((r,s,t),w) ∈ grammar.run x) ↔
      Listed x ∧ Ground (scene x) r ∧ w = spelling x.act := by
  constructor
  · rintro ⟨s,t,h⟩
    obtain ⟨⟨l,g,k,_⟩,_,_,_,_,p⟩ := (derivations ..).mp h
    exact ⟨l,g,((trace_unique p (traversed s.act).2).2.trans (congrArg spelling k))⟩
  · rintro ⟨l,g,rfl⟩
    refine ⟨mark x.act r,route x.act,(derivations ..).mpr ?_⟩
    exact ⟨⟨l,g,(mark_iff ..).mp rfl⟩,
      rfl,suffix_read,indeclinable _,unaugmented x.act,(traversed x.act).2⟩

theorem path_bound (x : Request) : (grammar.run x).length ≤ 2 := by
  have singleton : ∀ r, finish (mark x.act r) =
      [(route x.act,spelling x.act)] := by
    intro r
    have ok : checkRecord (mark x.act r) = true := (check_iff _).mpr rfl
    rw [finish,if_pos ok]
    change (pronounce x.act).toList = _
    rw [(traversed x.act).1]
    rfl
  change ((issue x).flatMap fun p =>
    (finish p.2).map fun q => ((p.1,p.2,q.1),q.2)).length ≤ 2
  unfold issue
  split
  · have le : (support (scene x)).length ≤ 2 :=
      List.length_filter_le _ [Grant.governor,.sufficient]
    simp only [List.flatMap_map,Function.comp_def,singleton,List.map_cons,List.map_nil]
    rw [← List.map_eq_flatMap,List.length_map]
    exact le
  · simp

theorem all_outputs (x : Request) (w : String) :
    w ∈ grammar.outputs x ↔ Eligible x ∧ w = spelling x.act := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨r,s,t⟩,h⟩
    obtain ⟨l,g,k⟩ := (licenses x r w).mp ⟨s,t,(grammar.checked ..).mpr h⟩
    exact ⟨⟨l,r,g⟩,k⟩
  · rintro ⟨⟨l,r,g⟩,k⟩
    obtain ⟨s,t,h⟩ := (licenses x r w).mpr ⟨l,g,k⟩
    exact ⟨(r,s,t),(grammar.checked ..).mp h⟩

/-- Retaining the first path's word is complete even when both rules fire. -/
def words (x : Request) := (grammar.outputs x).head?.toList

theorem words_iff (x : Request) (w : String) :
    w ∈ words x ↔ Eligible x ∧ w = spelling x.act := by
  cases h : grammar.outputs x with
  | nil => rw [← all_outputs,words,h]; simp
  | cons a ys =>
    have first := (all_outputs x a).mp (by rw [h]; simp)
    simp [words,h,first.1,first.2]

theorem word_bound (x : Request) : (words x).length ≤ 1 := by
  unfold words
  cases (grammar.outputs x).head? <;> simp

theorem one_spelling (x : Request) {w z : String} (p : w ∈ words x) (q : z ∈ words x) :
    w = z :=
  ((words_iff ..).mp p).2.trans ((words_iff ..).mp q).2.symm

/-! ## Controls -/

def shak : Link := {target := 7,head := .verb {key := .shak}}
def existsHere : Link := {target := 7,head := .verb {key := .bhu},existential := true}
def enough : Link :=
  {target := 7,head := .particle "alam",reading := .capability,degree := .enough}

def sample (links : List Link) (a : Action := .eat) : Request :=
  ⟨⟨[entry .eat],[entry .cook]⟩,a,7,links,.action⟩

theorem examples :
    words (sample [shak]) = ["bhoktum"] ∧
    words (sample [existsHere]) = ["bhoktum"] ∧
    words (sample [enough]) = ["bhoktum"] ∧
    words (sample [{enough with head := .nominal "paryāpta"}] .cook) = ["paktum"] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- One linked verbal reading meeting both tests, with repeated evidence. -/
def dual : Request :=
  let h := {shak with reading := .capability,degree := .enough}
  sample [h,h]

theorem two_paths :
    (grammar.run dual).map (fun p => p.1.1) = [.governor,.sufficient] ∧
    words dual = ["bhoktum"] := ⟨rfl,rfl⟩

theorem rejections :
    words (sample [{shak with target := 8}]) = [] ∧
    words (sample [{existsHere with existential := false}]) = [] ∧
    words (sample [{enough with reading := .prohibition}]) = [] ∧
    words (sample [{enough with degree := .deficient},{enough with reading := .other}]) = [] ∧
    words {sample [shak] with sense := .agent} = [] ∧
    words {sample [shak] with book := ⟨[],[entry .eat]⟩} = [] ∧
    finish {mark .eat .governor with pieces := [.dhatu .other 717,.krt .ktva]} = [] ∧
    "bhuktum" ∉ words dual ∧ "bhogtum" ∉ words dual ∧ "bhokitum" ∉ words dual := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,by decide,by decide⟩

end Panini.Whole.CapacityTumun
