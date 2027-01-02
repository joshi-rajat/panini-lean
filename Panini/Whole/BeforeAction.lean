import Panini.Certified.Nonfinite
import Panini.Certified.PronounScope
import Panini.Certified.RootChanges
import Panini.Certified.Absolutives
import Panini.Certified.Tense
import Panini.Whole.Agreement

/-!
# Nonfinite analyses and the history of a governing imperfect

At a selected occurrence the analyzer supplies candidate lexical entries,
ordered preverbs, word links, meanings and, for a spatial description,
the two points on their respective paths. Each clause licenses its own
alternatives. A regional deferral leaves the ordinary construction open.
The temporal ktvā test below can use such a deferral. Neither the spatial
test nor the regional tests presuppose an earlier action.

The nipātanas of 3.4.10–11 and 15 are checked as entire unaccented IAST
citations. Keep both analyses of vikhye. The kṛtya sense of avacakṣe
differs from the action reading of dṛśe. At the designation step read
the *suffix* after it loss. The lexical endings in ai or e license 1.1.39,
whereas ktvā requires identity under 1.1.40. A following opaque outer
layer can hide either source. The only boundary question is whether this
analysis licenses luk of an adjacent sup, assuming the latter supplied.
No compounding, lyap, other avyaya sources or later phonology.

For the ordinary temporal continuation use an unrepeated modifier and
a dated third-person active plural predicate. Require a directed link,
the same agent, and strict priority under every supplied dating, excluding
an already expressed action order and the self-contained yad veto. Assume
ordinary laṅ before more specific narrative rules. At pending jhi the
ordered stem history supplies two projections, the last grammatical unit
and the end of the audible concatenation. Stop at the school decisions
of 3.4.111–112 before later changes to surviving jh.

Follow the local readings in Certified.Nonfinite, Certified.Absolutives,
Certified.PronounScope and Certified.Tense. Compare Whole.LinkedTime
on other Vedic suffixes, Whole.FirstAction on the scope of the veto,
and Whole.SignLoss on the distinct sic-luk history.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.11.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.111.htm
-/

namespace Panini.Whole.BeforeAction
open Batch Certified Nonfinite

structure Point where
  path : Nat
  rank : Nat

structure Scene where
  event : Nat
  roots : List (Nat × Root)
  prefixes : List (Nat × String) := []
  words : List (Nat × String × Scope) := []
  vedic : Bool := false
  sense : Meaning := .action
  force : Force := .other
  places : List (Nat × Point × Point) := []
  covered : List Nat := []

def atEvent {α : Type} (x : Scene) (xs : List (Nat × α)) :=
  (xs.filter fun p => p.1 == x.event).map Prod.snd

theorem atEvent_iff {α : Type} (x : Scene) (xs : List (Nat × α)) (y : α) :
    y ∈ atEvent x xs ↔ (x.event,y) ∈ xs := by
  simp [atEvent,List.mem_map,Prod.exists]

def citation (x : Scene) (r : Root) (a : Suffix) (w : String) : Citation :=
  ⟨x.vedic,x.sense,atEvent x x.prefixes,r,a,w⟩

def lexicalForms : List (Suffix × String) :=
  [(.kai,"prayai"),(.ishyai,"rohiṣyai"),(.ishyai,"avyathiṣyai"),
   (.ke,"dṛśe"),(.ke,"vikhye"),(.esh,"avacakṣe")]

def readCitation (x : Scene) (r : Root) :=
  lexicalForms.filter fun p =>
    let q := citation x r p.1 p.2
    three q || sight q || ava q

def Listed (x : Scene) (r : Root) (a : Suffix) (w : String) :=
  let q := citation x r a w
  ThreeSpec q ∨ SightSpec q ∨ AvaSpec q

theorem listed (x : Scene) (r : Root) (a : Suffix) (w : String) (h : Listed x r a w) :
    (a,w) ∈ lexicalForms := by
  simp only [Listed,ThreeSpec,SightSpec,AvaSpec,Spells,citation] at h
  rcases h with ⟨_,_,h⟩ | ⟨_,_,rfl,h⟩ | ⟨_,_,_,_,rfl,rfl⟩
  · rcases h with ⟨_,_,rfl,rfl⟩ | ⟨_,_,rfl,rfl⟩ | ⟨_,_,rfl,rfl⟩ <;> decide
  · rcases h with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> decide
  · decide

theorem citation_iff (x : Scene) (r : Root) (a : Suffix) (w : String) :
    (a,w) ∈ readCitation x r ↔ Listed x r a w := by
  simp only [readCitation,List.mem_filter,Bool.or_eq_true,exactThree.iff_spec,
    exactSight.iff_spec,exactAva.iff_spec,or_assoc]
  exact ⟨And.right,fun h => ⟨listed x r a w h,h⟩⟩

/-- Invert the surface citation against the actual event's lexical
hypotheses. A single spelling can return different dhātus. -/
def parse (x : Scene) (w : String) :=
  (atEvent x x.roots).flatMap fun r =>
    ((readCitation x r).filter fun p => p.2 == w).map fun p => (r,p.1)

theorem parse_iff (x : Scene) (w : String) (r : Root) (a : Suffix) :
    (r,a) ∈ parse x w ↔ (x.event,r) ∈ x.roots ∧ Listed x r a w := by
  simp only [parse,List.mem_flatMap,List.mem_map,List.mem_filter,atEvent_iff,
    Prod.exists,Prod.mk.injEq,beq_iff_eq,citation_iff]
  constructor
  · rintro ⟨_,h,_,_,⟨e,rfl⟩,rfl,rfl⟩
    exact ⟨h,e⟩
  · rintro ⟨h,e⟩
    exact ⟨_,h,_,_,⟨e,rfl⟩,rfl,rfl⟩

def form (x : Scene) (r : Root) : List Part :=
  (atEvent x x.prefixes).map Part.pre ++ baseParts r ++ [.affix .ktva]

def input (x : Scene) (r : Root) (o : Result) : Input :=
  ⟨atEvent x x.prefixes,r,x.sense,o⟩

def regional (x : Scene) (r : Root) (o : Result) :=
  (atEvent x x.words).any (fun p => forbid ⟨input x r o,p.1,x.force⟩) ||
    exchange ⟨input x r o,"",x.force⟩

def Regional (x : Scene) (r : Root) :=
  x.sense = .action ∧
    ((x.force = .prohibition ∧ ∃ w k, (x.event,w,k) ∈ x.words ∧ (w = "alam" ∨ w = "khalu")) ∨
     (x.force = .exchange ∧ r = .meng))

theorem regional_iff (x : Scene) (r : Root) (o : Result) :
    regional x r o = true ↔ Regional x r ∧ (o = .build (form x r) ∨ o = .defer) := by
  simp only [regional,Bool.or_eq_true,List.any_eq_true,atEvent_iff,
    exactForbid.iff_spec,exactExchange.iff_spec,ForbidSpec,ExchangeSpec,
    EitherKtva,Takes,Form,input,form,Prod.exists,List.append_assoc,
    exists_eq_right,Regional]
  constructor
  · rintro (⟨w,k,m,hw,p,s,z⟩ | ⟨m,p,s,z⟩)
    · exact ⟨⟨s,.inl ⟨p,w,k,m,hw⟩⟩,z⟩
    · exact ⟨⟨s,.inr ⟨p,m⟩⟩,z⟩
  · rintro ⟨⟨s,⟨p,w,k,m,hw⟩ | ⟨p,m⟩⟩,z⟩
    · exact .inl ⟨w,k,m,hw,p,s,z⟩
    · exact .inr ⟨m,p,s,z⟩

/-- The comparison is between ranks on one path. Equal ranks and
points borrowed from another event cannot establish relative position. -/
def locate (x : Scene) (r : Root) :=
  (atEvent x x.places).any fun p =>
    p.1.path == p.2.path &&
    spatial ⟨input x r (.build (form x r)),some (p.1.rank,p.2.rank)⟩

def Spatial (x : Scene) :=
  x.sense = .action ∧ ∃ u v, (x.event,u,v) ∈ x.places ∧ u.path = v.path ∧
    (u.rank < v.rank ∨ v.rank < u.rank)

theorem locate_iff (x : Scene) (r : Root) : locate x r = true ↔ Spatial x := by
  simp [locate,List.any_eq_true,atEvent_iff,exactSpatial.iff_spec,SpatialSpec,
    Prod.exists,Spatial,Takes,Form,input,form,List.append_assoc,
    and_assoc,and_comm,and_left_comm]
  exact ⟨fun ⟨u,v,a,b,c,d⟩ => ⟨b,u,v,a,c,d⟩,fun ⟨b,u,v,a,c,d⟩ => ⟨u,v,a,b,c,d⟩⟩

inductive Choice where
  | cited (a : Suffix) (word : String)
  | ktva
  | defer
  deriving DecidableEq

def choices (x : Scene) (r : Root) : List Choice :=
  ((readCitation x r).map fun p => .cited p.1 p.2) ++
  (if regional x r (.build (form x r)) || locate x r then [.ktva] else []) ++
  (if regional x r .defer then [.defer] else [])

def Allowed (x : Scene) (r : Root) : Choice → Prop
  | .cited a w => Listed x r a w
  | .ktva => Regional x r ∨ Spatial x
  | .defer => Regional x r

theorem choices_iff (x : Scene) (r : Root) (k : Choice) :
    k ∈ choices x r ↔ Allowed x r k := by
  cases k <;> simp [choices,Allowed,List.mem_ite_nil_right,regional_iff,locate_iff,
    List.mem_map,Prod.exists,citation_iff]

/-! ## From the marked analysis to an adjacent sup -/

def inner : Choice → List PronounScope.Layer
  | .cited .kai _ => [.primary (.other [.ai])]
  | .cited .ishyai _ => [.primary (.other [.i,.«ṣ»,.y,.ai])]
  | .cited .ke _ | .cited .esh _ => [.primary (.other [.e])]
  | .ktva => [.primary .ktva]
  | _ => []

def layers (x : Scene) (k : Choice) :=
  inner k ++ if x.covered.contains x.event then [.other] else []

def visible (x : Scene) (k : Choice) :=
  PronounScope.via .byFinal (layers x k) || PronounScope.via .byIdentity (layers x k)

private theorem last_sound (ls : List PronounScope.Layer) :
    PronounScope.finalSpec ls ↔
    ∃ k, ls.getLast? = some (.primary k) ∧
      ∃ z ∈ [Sound.m,.e,.o,.ai,.au], PronounScope.affixEnd k = some z := by
  simp only [PronounScope.finalSpec,List.getLast?_eq_some_iff,exists_and_right]
  exact ⟨fun ⟨ys,k,h,z⟩ => ⟨k,⟨ys,h⟩,z⟩,fun ⟨k,⟨ys,h⟩,z⟩ => ⟨ys,k,h,z⟩⟩

private theorem named (ls : List PronounScope.Layer) :
    PronounScope.identitySpec ls ↔
      ls.getLast? = some (.primary .ktva) ∨ ls.getLast? = some (.primary .tosun) ∨
      ls.getLast? = some (.primary .kasun) := by
  simp only [PronounScope.identitySpec,List.getLast?_eq_some_iff,exists_or]

theorem visible_iff (x : Scene) (r : Root) (k : Choice) (h : Allowed x r k) :
    visible x k = true ↔ k ≠ .defer ∧ x.event ∉ x.covered := by
  rw [visible,Bool.or_eq_true,PronounScope.exactKrtFinal.iff_spec,
    PronounScope.exactKrtIdentity.iff_spec,last_sound,named]
  by_cases m : x.event ∈ x.covered
  · simp [layers,m]
  cases k with
  | defer => simp [layers,inner,m]
  | ktva => simp [layers,inner,m]
  | cited a w =>
    have mem := listed x r a w h
    simp [lexicalForms] at mem
    rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
      simp [layers,inner,m,PronounScope.affixEnd]

def eraseSup (x : Scene) (k : Choice) (v : RootChanges.GrCase) (n : RootChanges.Number) :=
  RootChanges.avyayaBase
    ⟨if visible x k then .otherAvyaya else .other,false,.sup v n,.luk⟩

-- connects: Panini.Certified.PronounScope | Panini.Certified.RootChanges | erase_iff | A later outer layer hides both the suffix-final and named-suffix grounds for erasing an adjacent sup.
theorem erase_iff (x : Scene) (r : Root) (k : Choice) (v : RootChanges.GrCase)
    (n : RootChanges.Number) (h : Allowed x r k) :
    eraseSup x k v n = true ↔ k ≠ .defer ∧ x.event ∉ x.covered := by
  rw [eraseSup,RootChanges.exactAvyaya.iff_spec,← visible_iff x r k h]
  cases e : visible x k <;> simp [RootChanges.avyayaSpec]

def analyze (x : Scene) (v : RootChanges.GrCase) (n : RootChanges.Number) :=
  (atEvent x x.roots).flatMap fun r =>
    (choices x r).map fun k => (r,k,eraseSup x k v n)

def Analysis (x : Scene) (r : Root) (k : Choice) (erased : Bool) :=
  (x.event,r) ∈ x.roots ∧ Allowed x r k ∧
  (erased = true ↔ k ≠ .defer ∧ x.event ∉ x.covered)

-- connects: Panini.Certified.Nonfinite | Panini.Certified.PronounScope | analysis_iff | The event's actual affix determines which indeclinable test can succeed and regional deferral supplies neither.
theorem analysis_iff (x : Scene) (v : RootChanges.GrCase) (n : RootChanges.Number)
    (r : Root) (k : Choice) (b : Bool) :
    (r,k,b) ∈ analyze x v n ↔ Analysis x r k b := by
  simp only [analyze,List.mem_flatMap,List.mem_map,atEvent_iff,choices_iff,
    Prod.mk.injEq,Analysis]
  constructor
  · rintro ⟨_,m,_,h,rfl,rfl,rfl⟩
    exact ⟨m,h,erase_iff _ _ _ _ _ h⟩
  · rintro ⟨m,h,e⟩
    refine ⟨_,m,_,h,rfl,rfl,?_⟩
    have t := (erase_iff x r k v n h).trans e.symm
    exact Bool.eq_iff_iff.mpr t

/-! ## The governing action

A history is in grammatical order. Even a silent intervening item
occupies its grammatical position. The history belongs to laṅ, so
there is no sic. A root key refers to the lexeme, independent of
changes already recorded in the audible part. -/

inductive Origin where
  | root (r : Absolutives.Root)
  | reduplicated (id : Nat)
  | inserted (id : Nat)
  deriving DecidableEq

structure Segment where
  origin : Origin
  audible : List Char
  deriving DecidableEq

def neighbor (t : Segment) : Absolutives.Neighbor :=
  match t.origin with
  | .root r => .root r
  | .reduplicated i => .abhyasta i
  | .inserted i => .other i

structure Head where
  event : Nat
  actor : Nat
  count : Nat
  calendar : Tense.Calendar
  history : List Segment
  school : B063.Tradition := .others

def personal (m : Head) (e : B063.Ending) : Absolutives.Personal :=
  let stem := m.history.flatMap Segment.audible
  {mode := .lang,current := some (.original B063.jhi),left := m.history.map neighbor,
   text := stem,teacher := m.school,result := (stem,e)}

def Immediate (m : Head) (o : Origin) :=
  ∃ pre tail, m.history = pre ++ [⟨o,tail⟩]

def Mandatory (m : Head) :=
  (∃ i, Immediate m (.reduplicated i)) ∨ Immediate m (.root .vidKnow)

def LongA (m : Head) :=
  ∃ pre last post, m.history = pre ++ last :: post ∧
    (∃ left, last.audible = left ++ ['ā']) ∧ ∀ t ∈ post, t.audible = []

/-- A grammatical neighbor cannot be recovered by scanning only
the pronounced characters. -/
theorem near (m : Head) (e : B063.Ending) (n : Absolutives.Neighbor) :
    Absolutives.Near (personal m e) n ↔
    ∃ t, m.history.getLast? = some t ∧ neighbor t = n := by
  rw [← Absolutives.near_iff]
  simp [personal,List.getLast?_map]

theorem immediate (m : Head) (o : Origin) :
    Immediate m o ↔ ∃ t, m.history.getLast? = some t ∧ t.origin = o := by
  simp only [Immediate,List.getLast?_eq_some_iff]
  constructor
  · rintro ⟨l,u,h⟩
    exact ⟨⟨_,u⟩,⟨l,h⟩,rfl⟩
  · rintro ⟨⟨_,u⟩,⟨l,h⟩,rfl⟩
    exact ⟨l,u,h⟩

theorem trigger (m : Head) (e : B063.Ending) :
    Absolutives.Trigger (personal m e) ↔ Mandatory m := by
  rw [Absolutives.Trigger,and_iff_right (Or.inl (show (personal m e).mode = .lang from rfl))]
  simp only [near,Mandatory,immediate]
  cases h : m.history.getLast? with
  | none => simp
  | some t => cases ht : t.origin <;> simp [neighbor,ht]

theorem directDvis (m : Head) (e : B063.Ending) :
    Absolutives.Near (personal m e) (.root .dvish) ↔ Immediate m (.root .dvish) := by
  rw [near,immediate]
  cases h : m.history.getLast? with
  | none => simp
  | some t => cases ht : t.origin <;> simp [neighbor,ht]

private theorem final_segment (xs : List Segment) :
    (∃ ys, xs.flatMap Segment.audible = ys ++ ['ā']) ↔
    ∃ pre last post, xs = pre ++ last :: post ∧
      (∃ left, last.audible = left ++ ['ā']) ∧ ∀ t ∈ post, t.audible = [] := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    constructor
    · intro h
      by_cases hz : ts.flatMap Segment.audible = []
      · refine ⟨[],t,ts,rfl,?_,List.flatMap_eq_nil_iff.mp hz⟩
        simpa [hz] using h
      · have hh : ∃ ys, ts.flatMap Segment.audible = ys ++ ['ā'] := by
          rw [← List.getLast?_eq_some_iff] at h ⊢
          simpa [List.getLast?_append,hz] using h
        obtain ⟨pre,last,post,he,ha,hp⟩ := ih.mp hh
        exact ⟨t :: pre,last,post,by simp [he],ha,hp⟩
    · rintro ⟨pre,last,post,he,⟨ys,ha⟩,hp⟩
      rw [he,List.flatMap_append,List.flatMap_cons,List.flatMap_eq_nil_iff.mpr hp,ha]
      exact ⟨pre.flatMap Segment.audible ++ ys,by simp [List.append_assoc]⟩

theorem exposed (m : Head) (e : B063.Ending) :
    Absolutives.EndsA (personal m e) ↔ LongA m :=
  final_segment m.history

def jus (m : Head) :=
  let p := personal m .jus
  Absolutives.generalJus p || Absolutives.imperfectA p || Absolutives.imperfectDvis p

def Changes (m : Head) :=
  Mandatory m ∨ ((LongA m ∨ Immediate m (.root .dvish)) ∧ m.school = .sakatayana)

theorem jus_iff (m : Head) : jus m = true ↔ Changes m := by
  have changed : Absolutives.ChangeTo (personal m .jus) .jus := ⟨rfl,rfl,rfl⟩
  have lost : ¬Absolutives.ChangeTo (personal m .jus) (.original B063.jhi) :=
    fun h => nomatch h.2.2
  have lang : (personal m .jus).mode = .lang := rfl
  have teacher : (personal m .jus).teacher = m.school := rfl
  have school : Absolutives.SchoolSpec (personal m .jus) ↔
      ¬Mandatory m ∧ m.school = .sakatayana := by
    rw [Absolutives.SchoolSpec,trigger,teacher,and_iff_right lang]
    constructor
    · rintro ⟨n,⟨t,_⟩ | ⟨_,bad⟩⟩
      · exact ⟨n,t⟩
      · exact False.elim (lost bad)
    · exact fun ⟨n,t⟩ => ⟨n,.inl ⟨t,changed⟩⟩
  simp only [jus,Bool.or_eq_true,Absolutives.exactGeneralJus.iff_spec,
    Absolutives.exactImperfectA.iff_spec,Absolutives.exactImperfectDvis.iff_spec,
    Absolutives.GeneralSpec,Absolutives.ImperfectASpec,Absolutives.ImperfectDvisSpec,
    school,trigger,exposed,directDvis,changed,Changes]
  by_cases k : Mandatory m <;> simp [k,or_and_right]

def ending (m : Head) := if jus m then B063.Ending.jus else .original B063.jhi

def Decision (m : Head) (e : B063.Ending) :=
  (Changes m ∧ e = .jus) ∨ (¬Changes m ∧ e = .original B063.jhi)

theorem ending_iff (m : Head) (e : B063.Ending) :
    ending m = e ↔ Decision m e := by
  rw [ending,Decision,← jus_iff]
  cases jus m <;> simp <;> exact eq_comm

/-! ## Ordinary continuation after the regional option

There is a single occurrence on the left with a known last instant.
A temporal heading with multiple readings must place *every* beginning
after that instant. The same readings must end before dawn for laṅ.
Pending complements and the scope of yad belong to the modifier. -/

structure Link where
  modifier : Scene
  actor : Nat
  finish : Nat
  main : Head
  dependencies : List (Nat × Nat)
  awaiting : List (Nat × Nat) := []

def phase (x : Link) (r : Root) (s : Tense.Span) (o : Result) : Sequence :=
  { i := input x.modifier r o, agent := x.actor, mainAgent := x.main.actor
    time := x.finish, mainTime := s.start
    upapadas := atEvent x.modifier x.modifier.words
    unfilled := atEvent x.modifier x.awaiting }

def testPair (x : Link) (r : Root) (s : Tense.Span) :=
  let w := form x.modifier r
  earlier (phase x r s (.build w)) && !veto (phase x r s (.block w))

def OpenOrder (x : Link) :=
  ∀ w, (x.modifier.event,w,Scope.actionOrder) ∉ x.modifier.words

def CompleteYad (x : Link) :=
  (∃ scope, (x.modifier.event,"yad",scope) ∈ x.modifier.words) ∧
  ¬∃ t, (x.modifier.event,t) ∈ x.awaiting

def PriorAt (x : Link) (s : Tense.Span) :=
  x.actor = x.main.actor ∧ x.finish < s.start ∧ OpenOrder x

theorem priorAt (x : Link) (r : Root) (s : Tense.Span) (o : Result) :
    Prior (phase x r s o) ↔ PriorAt x s := by
  simp only [Prior,phase,atEvent_iff,PriorAt,OpenOrder]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · exact fun h w m => h (w,.actionOrder) m rfl
  · rintro h ⟨w,k⟩ m e
    change k = .actionOrder at e
    subst k
    exact h w m

theorem completeYad (x : Link) :
    ((∃ p ∈ atEvent x.modifier x.modifier.words, p.1 = "yad") ∧
      atEvent x.modifier x.awaiting = []) ↔ CompleteYad x := by
  simp only [CompleteYad,Prod.exists,atEvent_iff]
  apply and_congr
  · exact ⟨fun ⟨_,k,m,e⟩ => ⟨k,e ▸ m⟩,fun ⟨k,m⟩ => ⟨_,k,m,rfl⟩⟩
  · constructor
    · rintro h ⟨t,m⟩
      have ht := (atEvent_iff x.modifier x.awaiting t).mpr m
      simp [h] at ht
    · intro h
      apply List.eq_nil_iff_forall_not_mem.mpr
      exact fun t m => h ⟨t,(atEvent_iff _ _ t).mp m⟩

theorem testPair_iff (x : Link) (r : Root) (s : Tense.Span) :
    testPair x r s = true ↔
      PriorAt x s ∧ x.modifier.sense = .action ∧ ¬CompleteYad x := by
  have yes :
      earlier (phase x r s (.build (form x.modifier r))) = true ↔
      PriorAt x s ∧ x.modifier.sense = .action := by
    rw [exactEarlier.iff_spec,EarlierSpec,priorAt]
    simp [Takes,Form,phase,input,form,List.append_assoc]
  have no :
      veto (phase x r s (.block (form x.modifier r))) = true ↔
      CompleteYad x ∧ PriorAt x s ∧ x.modifier.sense = .action := by
    rw [exactVeto.iff_spec,VetoSpec,priorAt,← completeYad]
    simp [Blocks,Form,phase,input,form,List.append_assoc,and_assoc]
  simp only [testPair,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,yes,no]
  exact ⟨fun ⟨h,n⟩ => ⟨h.1,h.2,fun c => n ⟨c,h⟩⟩,
    fun ⟨p,a,o⟩ => ⟨⟨p,a⟩,fun n => o n.1⟩⟩

def qualifies (x : Link) (r : Root) :=
  x.modifier.event != x.main.event &&
  x.dependencies.contains (x.modifier.event,x.main.event) &&
  (Tense.times x.main.calendar).all (testPair x r)

def Qualifies (x : Link) :=
  x.modifier.event ≠ x.main.event ∧
  (x.modifier.event,x.main.event) ∈ x.dependencies ∧ x.actor = x.main.actor ∧
  (∀ s ∈ Tense.times x.main.calendar, x.finish < s.start) ∧
  OpenOrder x ∧ x.modifier.sense = .action ∧ ¬CompleteYad x

theorem qualifies_iff (x : Link) (r : Root) :
    qualifies x r = true ↔ Qualifies x := by
  simp only [qualifies,Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem,
    List.all_eq_true,testPair_iff,PriorAt,Qualifies]
  constructor
  · rintro ⟨⟨n,e⟩,h⟩
    obtain ⟨⟨a,_,o⟩,s,y⟩ := h x.main.calendar.first (List.mem_cons_self ..)
    exact ⟨n,e,a,fun t m => (h t m).1.2.1,o,s,y⟩
  · rintro ⟨n,e,a,b,o,s,y⟩
    exact ⟨⟨n,e⟩,fun t m => ⟨⟨a,b t m,o⟩,s,y⟩⟩

def lexicalHead (s : Segment) :=
  match s.origin with
  | .inserted _ => false
  | _ => true

def Rooted (m : Head) :=
  ∃ t ∈ m.history, (∃ r, t.origin = .root r) ∨ ∃ i, t.origin = .reduplicated i

theorem rooted (m : Head) : m.history.any lexicalHead = true ↔ Rooted m := by
  have source (t : Segment) :
      lexicalHead t = true ↔ (∃ r, t.origin = .root r) ∨ ∃ i, t.origin = .reduplicated i := by
    cases h : t.origin <;> simp [lexicalHead,h]
  simp only [List.any_eq_true,source,Rooted]

def ready (m : Head) :=
  m.history.any lexicalHead &&
  Tense.imperfect {time := m.calendar,result := .give .lan} &&
    Agreement.counted m.count .parasmai (Agreement.make .parasmai .prathama .bahu)

def Ready (m : Head) := Rooted m ∧ Tense.Earlier m.calendar ∧ 3 ≤ m.count

-- connects: Panini.Certified.Tense | Panini.Whole.Agreement | ready_iff | All candidate intervals and the controller count must support the laṅ jhi position.
theorem ready_iff (m : Head) : ready m = true ↔ Ready m := by
  rw [ready,Bool.and_eq_true,Bool.and_eq_true,rooted,
    Tense.exactEarlier.iff_spec,Tense.ImperfectLaw,Agreement.count_iff]
  exact ⟨fun ⟨⟨l,t,_⟩,n⟩ => ⟨l,t,n⟩,fun ⟨l,t,n⟩ => ⟨⟨l,t,rfl⟩,n⟩⟩

structure Pair where
  source : Root
  modifier : List Part
  stem : List Char
  ending : B063.Ending
  deriving DecidableEq

def realize (x : Link) (r : Root) : Pair :=
  ⟨r,form x.modifier r,x.main.history.flatMap Segment.audible,ending x.main⟩

def ordinary (x : Link) :=
  if ready x.main then
    ((atEvent x.modifier x.modifier.roots).filter (qualifies x)).map (realize x)
  else []

def LicensedPair (x : Link) (p : Pair) :=
  Ready x.main ∧ (x.modifier.event,p.source) ∈ x.modifier.roots ∧ Qualifies x ∧
  Form (input x.modifier p.source .defer) .ktva p.modifier ∧
  p.stem = x.main.history.flatMap Segment.audible ∧ Decision x.main p.ending

-- connects: Panini.Certified.Nonfinite | Panini.Certified.Absolutives | ordinary_iff | The shared agent and phase of the modifying action constrain the very imperfect whose grammatical and audible edges decide the pending jhi.
theorem ordinary_iff (x : Link) (p : Pair) :
    p ∈ ordinary x ↔ LicensedPair x p := by
  rcases p with ⟨r,ps,cs,e⟩
  simp only [ordinary,List.mem_ite_nil_right,ready_iff,List.mem_map,List.mem_filter,
    atEvent_iff,qualifies_iff,realize,Pair.mk.injEq,ending_iff,LicensedPair,
    Form,input,form,List.append_assoc]
  constructor
  · rintro ⟨t,_,⟨m,q⟩,rfl,u,v,d⟩
    exact ⟨t,m,q,u.symm,v.symm,d⟩
  · rintro ⟨t,m,q,u,v,d⟩
    exact ⟨t,_,⟨m,q⟩,rfl,u.symm,v.symm,d⟩

/-- A deferral preserves the lexical hypothesis. It supplies neither
the time order nor a way around the independent yad prohibition. -/
def resume (x : Link) :=
  (ordinary x).filter fun p => regional x.modifier p.source .defer

theorem resume_iff (x : Link) (p : Pair) :
    p ∈ resume x ↔ Regional x.modifier p.source ∧ LicensedPair x p := by
  simp [resume,ordinary_iff,regional_iff,and_comm]

/-- Recover exactly the deferred source from the full first-stage
output. The same root hypothesis must survive in the ordinary pair. -/
theorem resume_from_analysis (x : Link) (p : Pair) (v : RootChanges.GrCase)
    (n : RootChanges.Number) :
    p ∈ resume x ↔ (p.source,.defer,false) ∈ analyze x.modifier v n ∧ p ∈ ordinary x := by
  rw [resume_iff,analysis_iff,ordinary_iff]
  simp only [Analysis,Allowed,ne_eq,not_true_eq_false,false_and,Bool.false_eq_true,
    iff_self,and_true]
  exact ⟨fun ⟨r,h⟩ => ⟨⟨h.2.1,r⟩,h⟩,fun ⟨⟨_,r⟩,h⟩ => ⟨r,h⟩⟩

/-- A successful continuation can be constructed without a proposed
ending. The two schools differ in the choice, never in its existence. -/
theorem progress (x : Link) (r : Root) :
    (∃ p ∈ resume x, p.source = r) ↔
    (x.modifier.event,r) ∈ x.modifier.roots ∧ Regional x.modifier r ∧
      Ready x.main ∧ Qualifies x := by
  constructor
  · rintro ⟨p,h,rfl⟩
    obtain ⟨a,t,m,q,_⟩ := (resume_iff x p).mp h
    exact ⟨m,a,t,q⟩
  · rintro ⟨m,a,t,q⟩
    refine ⟨realize x r,(resume_iff _ _).mpr ⟨a,t,m,q,?_,rfl,?_⟩,rfl⟩
    · simp [Form,realize,input,form,List.append_assoc]
    · exact (ending_iff x.main _).mp rfl

/-- The teacher is recoverable from the ending precisely at a
residual ā or dviṣ site. Compulsory jus eliminates this contrast. -/
theorem schools (m : Head) :
    ending {m with school := .sakatayana} ≠ ending {m with school := .others} ↔
      ¬Mandatory m ∧ (LongA m ∨ Immediate m (.root .dvish)) := by
  have first : jus {m with school := .sakatayana} = true ↔
      Mandatory m ∨ (LongA m ∨ Immediate m (.root .dvish)) := by
    rw [jus_iff,Changes,and_iff_left rfl]
    rfl
  have rest : jus {m with school := .others} = true ↔ Mandatory m := by
    rw [jus_iff,Changes]
    exact ⟨fun h => h.elim id (fun q => nomatch q.2),Or.inl⟩
  by_cases h : Mandatory m
  · simp only [ending,if_pos (first.mpr (.inl h)),if_pos (rest.mpr h),h]
    simp
  · have h₂ := mt rest.mp h
    by_cases z : LongA m ∨ Immediate m (.root .dvish)
    · simp [ending,first.mpr (.inr z),h₂,h,z]
    · have h₁ := mt first.mp (not_or.mpr ⟨h,z⟩)
      simp [ending,h₁,h₂,h,z]

/-! ## Checks on linked readings

Use the lexical citations of Certified.Nonfinite and the ayā and
adviṣ stem histories of Certified.Absolutives. The paired scenes
exercise the interface and are not claimed as textual quotations. -/

private def look : Scene :=
  {event := 9,roots := [(9,.cakshing),(9,.khya),(9,.drsh),(6,.cakshing)],
   prefixes := [(6,"ava"),(9,"vi")],vedic := true}

theorem alternatives :
    parse look "vikhye" = [(.cakshing,.ke),(.khya,.ke)] ∧
    parse {look with prefixes := [(9,"ava")],sense := .krtyaObject} "avacakṣe" =
      [(.cakshing,.esh)] ∧
    parse {look with prefixes := [(9,"ava")]} "avacakṣe" = [] ∧
    parse {look with vedic := false} "vikhye" = [] ∧
    parse {look with prefixes := [(9,"ava"),(9,"vi")]} "vikhye" = [] := by decide

private def rising : Scene := {event := 2,roots := [(2,.ruh)],vedic := true}

theorem outer_layer :
    analyze rising .first .sg = [(.ruh,.cited .ishyai "rohiṣyai",true)] ∧
    analyze {rising with covered := [2]} .first .sg =
      [(.ruh,.cited .ishyai "rohiṣyai",false)] ∧
    parse {rising with roots := [(2,.ya)],prefixes := [(2,"pra")]} "prayai" = [(.ya,.kai)] ∧
    parse {rising with roots := [(2,.vyath)],prefixes := [(2,"nañ")]} "avyathiṣyai" =
      [(.vyath,.ishyai)] := by decide

private def exchangeScene : Scene :=
  {event := 7,roots := [(7,.meng)],prefixes := [(7,"apa")],force := .exchange}

private def stopScene : Scene :=
  {event := 7,roots := [(7,.krny)],words := [(7,"alam",.other)],force := .prohibition}

theorem regional_options :
    analyze exchangeScene .second .du = [(.meng,.ktva,true),(.meng,.defer,false)] ∧
    analyze stopScene .third .sg = [(.krny,.ktva,true),(.krny,.defer,false)] ∧
    analyze {stopScene with words := [(8,"alam",.other)]} .third .sg = [] ∧
    analyze {exchangeScene with roots := [(7,.other 5)]} .first .pl = [] := by decide

private def place (u v : Point) : Scene :=
  {event := 3,roots := [(3,.other 3)],places := [(3,u,v)]}

theorem opposite_ranks :
    analyze (place ⟨2,1⟩ ⟨2,8⟩) .seventh .sg = [(.other 3,.ktva,true)] ∧
    analyze (place ⟨2,8⟩ ⟨2,1⟩) .seventh .sg = [(.other 3,.ktva,true)] ∧
    analyze (place ⟨2,1⟩ ⟨2,1⟩) .seventh .sg = [] ∧
    analyze (place ⟨2,1⟩ ⟨3,8⟩) .seventh .sg = [] := by decide

private def action : Head :=
  {event := 8,actor := 4,count := 3,calendar := ⟨40,30,20,⟨22,some 2⟩,[]⟩,
   history := [⟨.root .other,"ayā".toList⟩]}

private def priorExchange : Link := ⟨exchangeScene,4,21,action,[(7,8)],[]⟩

theorem resumed_histories :
    resume priorExchange =
      [⟨.meng,[.pre "apa",.base .meng,.affix .ktva],"ayā".toList,.original B063.jhi⟩] ∧
    resume {priorExchange with main := {action with school := .sakatayana}} =
      [⟨.meng,[.pre "apa",.base .meng,.affix .ktva],"ayā".toList,.jus⟩] ∧
    resume {priorExchange with finish := 22} = [] ∧
    resume {priorExchange with actor := 3} = [] ∧
    resume {priorExchange with main := {action with count := 2}} = [] ∧
    resume {priorExchange with main := {action with
      calendar := {action.calendar with more := [⟨31,some 1⟩]}}} = [] := by decide

private def selfContained : Link :=
  {priorExchange with modifier := {exchangeScene with words := [(7,"yad",.other)]}}

theorem veto_scope :
    resume selfContained = [] ∧
    resume {selfContained with awaiting := [(8,1)]} = [] ∧
    resume {selfContained with awaiting := [(7,1)]} = resume priorExchange ∧
    analyze selfContained.modifier .first .sg = [(.meng,.ktva,true),(.meng,.defer,false)] := by
  decide

private def dvis : Head :=
  {action with history := [⟨.root .dvish,"adviṣ".toList⟩],school := .sakatayana}

theorem immediate_or_audible :
    ending dvis = .jus ∧ ending {dvis with school := .others} = .original B063.jhi ∧
    ending {dvis with history := dvis.history ++ [⟨.inserted 9,[]⟩]} = .original B063.jhi ∧
    ending {dvis with history := action.history ++ [⟨.inserted 9,[]⟩]} = .jus ∧
    ending {action with history := [⟨.root .vidKnow,"avid".toList⟩]} = .jus ∧
    ending {action with history := [⟨.reduplicated 1,"adadā".toList⟩]} = .jus := by decide

end Panini.Whole.BeforeAction
