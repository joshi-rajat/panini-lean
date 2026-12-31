import Panini.Batch.B150
import Panini.Certified.InitialGrade
import Panini.Whole.Belonging
import Panini.Whole.PlaceRead
import Panini.Whole.PlaceNames

/-!
# A second taddhita on śvābhastri, compared with śvapada

The inputs are two analyzed śvan-first bahuvrīhis after n-loss and
subordinate shortening. We take the short first member at the point of
suffix selection on śvapada, then the independent length in śauvāpada
as in Nyāsa. For śvabhastra we allow a primary association or one on
a newly derived gotra name. No user-supplied iñ, intervening citation,
outer affix, grading history or selection of a spelling.

Kāśikā and Nyāsa ad 7.3.4, 8 and 9. Śvābhastriḥ, śvābhastram, śvāpadam
and śauvāpadam are cited. The iñ on the prior derivative remains operative
even when its i is lost. The 7.3.8 passage does not specify an emblem.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.4.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.8.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.9.htm
The śvan supplement under anyeṣām api dṛśyate is numbered 6.3.137 here.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/

Use a primary gotra reading for descent with no narrower lexical grant.
The Nyāsa's iñaś ca (4.2.112 in Puṣpā) offers aṇ over cha. We check
the *later* tasya idam competition including gotra vuñ and its aṇ
exception for lakṣaṇa, as with dākṣam. The emblem interpretation of
śvābhastram, ordinary gotra śvābhastrakam and direct śauvabhastram
are predictions of this scoped analysis. The underlying gotra status,
ordinary noncorporate object vs distinguishing emblem, linked genitive
and contextual readings are semantic evidence. We take the derivation
branch, normal bha contact, nasal glide of vuñ and neuter nom. sg.
No free phrase, cha interpretation of an already long śvāpada,
other gotra classes, school or pupil sense, accent or external junction.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.95.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.120.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.126.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.127.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm

WeakStem treats simple śvan. MeansOfTravel uses the *current* ika on
śvagaṇa. Here the outer exponent always begins with a, and Belonging's
previously external lineage citation is generated from the first grant.
-/

namespace Panini.Whole.DogGrade

open Certified Batch
open VrddhiBases (Text)

inductive Base where
  | paw | bellows | family
  deriving DecidableEq

inductive Object where
  | possession | emblem
  deriving DecidableEq

structure Input where
  base : Base
  object : Object := .possession
  innerOrder : List Nat := [1,2]
  governor : Nat := 2
  role : Materials.Case := .gen
  sense : Materials.Relation := .belonging
  intended : Nat := 1
  conveyed : List Nat := [1]
  earlier : List RegionalDerivation.Entry := []

structure Host where
  last : String
  sounds : Text
  line : Option Descendant.Word := none
  deriving DecidableEq

def primary (last : String) : Host := ⟨last,"Sva".toList ++ last.toList,none⟩

def past (s : Host) : List String :=
  match s.line with
  | none => []
  | some w => w.layers.reverse.map fun l => match l.mark with
    | .known a => String.mk (VrddhiStem.citation a)
    | .other k => k

def member (s : Host) : VrddhiBases.Member :=
  ⟨['S','v'], if s.sounds[2]? == some 'A' then .aa else .a, s.sounds.drop 3⟩

inductive Award where
  | inner (a : B068.Affix)
  | outer (a : PlaceRead.Suffix)
  deriving DecidableEq

def citation : Award → Text
  | .inner a => VrddhiStem.citation a
  | .outer a => PlaceRead.citation a

def body : Award → Text
  | .inner a => VrddhiStem.expose a
  | .outer a => PlaceRead.exponent a

def marked (a : Award) : VrddhiBases.Affix :=
  ⟨.taddhita,(KinName.release (citation a)).2,String.mk (citation a)⟩

inductive Mode where
  | grade | insert
  deriving DecidableEq

def edit (s : Host) : Mode → Text
  | .grade => VrddhiBases.render true (member s)
  | .insert => (VrddhiBases.aic (member s)).getD []

def ask (s : Host) (a : Award) (m : Mode) : InitialGrade.Initial :=
  {first := "Svan", others := [s.last], whole := String.mk s.sounds,
   member := member s, affix := marked a, exponent := body a,
   past := past s, out := edit s m}

/-- Test the restoration at its own output even while considering the
competing insertion. The pada option can support either candidate. -/
def accepts (s : Host) (a : Award) (m : Mode) : Bool :=
  InitialGrade.dogPaw (ask s a m) ||
    match m with
    | .grade => InitialGrade.dogGrade (ask s a .grade)
    | .insert => !InitialGrade.dogGrade (ask s a .grade) &&
        InitialGrade.insertRun (ask s a .insert)

def Trigger (s : Host) (a : Award) : Prop :=
  citation a = ['i','Y'] ∨ (body a).head? = some 'i' ∨ (past s).getLast? = some "iY"

def Allowed (s : Host) (a : Award) (m : Mode) : Prop :=
  s.last = "pada" ∨ match m with
    | .grade => Trigger s a
    | .insert => ¬ Trigger s a

private theorem marked_ok (a : Award) : VrddhiBases.Marked (marked a) := by
  rw [← VrddhiBases.marked_iff]
  cases a with
  | inner b => cases b <;> rfl
  | outer b => cases b <;> rfl

private theorem insertion (s : Host) (a : Award) :
    InitialGrade.Insert (ask s a .insert) :=
  ⟨marked_ok a,by simp [InitialGrade.Doors,ask],(VrddhiBases.aic_iff ..).mp rfl⟩

private theorem restored (s : Host) (a : Award) :
    InitialGrade.Restored (ask s a .grade) :=
  ⟨marked_ok a,⟨_,(insertion s a).2.2⟩,(VrddhiBases.render_iff ..).mp rfl⟩

theorem trigger_iff (s : Host) (a : Award) :
    InitialGrade.dogGrade (ask s a .grade) = true ↔ Trigger s a := by
  rw [InitialGrade.exactDogGrade.iff_spec,InitialGrade.DogGrade,
    and_iff_left (restored s a)]
  have key : (marked a).key = "iY" ↔ citation a = ['i','Y'] := by
    change String.mk (citation a) = String.mk ['i','Y'] ↔ _
    exact ⟨fun h => congrArg String.toList h,fun h => congrArg String.mk h⟩
  simp [InitialGrade.Dog,ask,key,Trigger,← List.getLast?_eq_some_iff,
    ← List.head?_eq_some_iff]

theorem accepts_iff (s : Host) (a : Award) (m : Mode) :
    accepts s a m = true ↔ Allowed s a m := by
  have opt : InitialGrade.dogPaw (ask s a m) = true ↔ s.last = "pada" := by
    have ok : InitialGrade.Restored (ask s a m) ∨ InitialGrade.Insert (ask s a m) := by
      cases m
      · exact .inl (restored s a)
      · exact .inr (insertion s a)
    rw [InitialGrade.exactDogPaw.iff_spec,InitialGrade.DogPaw,and_iff_left ok]
    simp [ask,← List.getLast?_eq_some_iff]
  have general := (InitialGrade.exactInsert.iff_spec _).mpr (insertion s a)
  rw [accepts.eq_def,Bool.or_eq_true,opt]
  cases m <;> simp [Allowed,general,trigger_iff,Bool.eq_false_iff]

/-- Preserve the actual grade, including au where inserted. Lengthening
only changes the last sound of the first member. -/
def stretch (s : Host) (m : Mode) : Text :=
  let z := edit s m
  let n := if m = .insert then 4 else 3
  if (B150.forms "Sva" (.member s.last)).contains "SvA"
  then B150.stretch (z.take n) ++ z.drop n else z

def combine (s : Host) (a : Award) (m : Mode) : Text :=
  VrddhiStem.clip (stretch s m) (body a) ++ body a

def stems (s : Host) (a : Award) :=
  ([Mode.grade,.insert].filter (accepts s a)).map fun m => (m,combine s a m)

def Exposed : Award → Text → Prop
  | .inner b => VrddhiStem.Exposed b
  | .outer b => PlaceRead.Exposed b

theorem exposed_iff (a : Award) (e : Text) : Exposed a e ↔ e = body a := by
  cases a with
  | inner b => exact VrddhiStem.exposed_iff b e
  | outer b => exact PlaceRead.exposed_iff b e

def Spelling (s : Host) (a : Award) (m : Mode) (z : Text) :=
  Allowed s a m ∧ ∃ e b, Exposed a e ∧ VrddhiStem.Contact (stretch s m) b ∧ z = b ++ e

-- connects: Panini.Certified.InitialGrade | Panini.Whole.VrddhiStem | stems_iff | The current i or historical iñ controls restoration while the right edge can lose that very i.
-- connects: Panini.Certified.InitialGrade | Panini.Whole.PlaceRead | stems_iff | The same outer citation supplies the markers and the actual exponent after vu substitution.
theorem stems_iff (s : Host) (a : Award) (m : Mode) (z : Text) :
    (m,z) ∈ stems s a ↔ Spelling s a m z := by
  have all : m ∈ [Mode.grade,.insert] := by cases m <;> decide
  simp only [stems,List.mem_map,List.mem_filter,Prod.mk.injEq,accepts_iff,
    Spelling,exposed_iff]
  constructor
  · rintro ⟨_,⟨_,h⟩,rfl,rfl⟩
    exact ⟨h,_,_,rfl,(VrddhiStem.contact_iff _ _ _).mpr rfl,rfl⟩
  · rintro ⟨h,e,b,rfl,k,rfl⟩
    exact ⟨m,⟨all,h⟩,rfl,by rw [(VrddhiStem.contact_iff _ (body a) _).mp k]; rfl⟩

/-! ## The input to tasya idam -/

def kin (x : Input) : Descendant.Request :=
  {family := {stem := "śvabhastra",analysis := x.innerOrder,
              governor := x.governor,grade := .gotra}}

/-- Only the regular granted branch of the lexicalized name is in scope.
Record its actual layer and build its citation with the same suffix. -/
def sources (x : Input) : List Host :=
  match x.base with
  | .paw => [primary "pada"]
  | .bellows => [primary "Bastra"]
  | .family =>
    let d := kin x
    if Descendant.authorized d.family then
      let f := Descendant.regular d
      let w := Descendant.word (Descendant.put d f) false
      (stems (primary "Bastra") (.inner f.2)).map fun p => ⟨"Bastra",p.2,some w⟩
    else []

def Source (x : Input) : Prop :=
  x.base = .family → (∃ tail, x.innerOrder = 1 :: tail ∧ 2 ∈ tail) ∧ x.governor = 2

def ancestor : Descendant.Word := ⟨1,"śvabhastra",[⟨.gotra,.known .«iñ»⟩]⟩

def received : Base → Host
  | .paw => primary "pada"
  | .bellows => primary "Bastra"
  | .family => ⟨"Bastra","SvABastri".toList,some ancestor⟩

theorem inherited (x : Input) (h : FamilyNames.Eligible (kin x).family) :
    Descendant.regular (kin x) = ("śvabhastra",.«iñ») := by
  exact ((Descendant.regular_iff (kin x) h _).mpr
    (.inl ⟨⟨"śvabhastr".toList,rfl⟩,rfl⟩)).symm

theorem inner :
    stems (primary "Bastra") (.inner .«iñ») = [(.grade,"SvABastri".toList)] := by
  have h : Trigger (primary "Bastra") (.inner .«iñ») := .inl rfl
  unfold stems
  simp only [List.filter_cons,accepts_iff,Allowed,h,not_true_eq_false,
    show (primary "Bastra").last ≠ "pada" by decide,false_or,if_true,if_false]
  rfl

-- connects: Panini.Whole.Descendant | Panini.Certified.InitialGrade | sources_eq | Genitive eligibility and short-a descent supply the actual first suffix and the generated stem retained with it.
open scoped Classical in
theorem sources_eq (x : Input) : sources x = if Source x then [received x.base] else [] := by
  classical
  have auth : Descendant.authorized (kin x).family = true ↔
      (∃ t, x.innerOrder = 1 :: t ∧ 2 ∈ t) ∧ x.governor = 2 := by
    rw [Descendant.authorized_iff]
    simp [FamilyNames.Eligible,FamilyNames.Descent,kin]
  cases hb : x.base with
  | paw | bellows => simp [sources,Source,hb,received]
  | family =>
    by_cases h : Descendant.authorized (kin x).family = true
    · have g := inherited x ((Descendant.authorized_iff _).mp h)
      simp only [sources,hb,h,if_true,g,inner,Source,true_implies,auth.mp h]
      rfl
    · simp [sources,hb,h,Source,mt auth.mpr h]

def iast (s : Text) : String := (Grammar.Phonemes.slpToIAST? (String.mk s)).getD ""

def relation (x : Input) (s : Host) : Belonging.Input :=
  {f := {stem := iast s.sounds, role := x.role, sense := x.sense,
         target := match x.object with
           | .possession => .other
           | .emblem => .emblem},
   origin := match s.line with
     | none => .noun (some (.other,iast s.last.toList)) .other
     | some w => .lineage w,
   intended := x.intended,expressed := x.conveyed,index := x.earlier}

def Association (x : Input) :=
  x.role = .gen ∧ x.sense = .belonging ∧ x.intended ∈ x.conveyed ∧
  RegionalDerivation.Fresh x.intended x.earlier

theorem scope_iff (x : Input) :
    Belonging.Scope (relation x (received x.base)) ↔ Association x := by
  have familyName : iast (received .family).sounds = "śvābhastri" := rfl
  cases b : x.base <;>
    simp [Belonging.Scope,Belonging.Anchored,Belonging.CorporateLine,Belonging.Input.group,
      Belonging.Change,Belonging.Input.single,Belonging.Association,Belonging.NamedLine,
      Materials.Related,Materials.Support,relation,Association,received,primary,
      ancestor,show iast ['S','v','A','B','a','s','t','r','i'] = "śvābhastri" from familyName,
      Materials.raivatika,and_assoc]

inductive Last where
  | an | vunj
  deriving DecidableEq

def Last.key : Last → Materials.Mark
  | .an => .an
  | .vunj => .vunj

def Last.affix : Last → PlaceRead.Suffix
  | .an => .an
  | .vunj => .vunj

/-- On an actual lineage the residual input to the later rules must
carry the earlier aṇ prescription, despite the new first vowel being
vṛddha. We use the marked layer, not an inference from final i. -/
def inheritedRequest (x : Input) (s : Host) (w : Descendant.Word) : PlaceNames.Request :=
  let layer := w.layers.head?
  let affix := if layer.map FamilyNames.Layer.mark == some (.known .«iñ») then "iñ" else ""
  let gotra := layer.map FamilyNames.Layer.grade == some .gotra
  {frame := {stem := String.mk s.sounds,source := w.source,role := .gen,
             relation := .remaining .gen},
   reading := .derived ⟨affix,gotra,false,.other⟩,
   intended := x.intended,index := x.earlier}

def background (x : Input) (s : Host) :=
  match s.line with
  | none => true
  | some w =>
    let i := inheritedRequest x s w
    (PlaceNames.derive i).contains (true,PlaceNames.attach i "aṇ")

theorem prior_offer (x : Input) (h : Association x) :
    background x (received x.base) = true := by
  cases x.base with
  | paw | bellows => rfl
  | family =>
    let i := inheritedRequest x (received .family) ancestor
    let xs := (Grammar.Phonemes.readSLP? i.frame.stem).getD []
    have fresh : (!RegionalDerivation.prior i.intended i.index) = true :=
      (RegionalDerivation.fresh_iff ..).mpr h.2.2.2
    have ready : PlaceNames.Ready i xs := by
      apply (PlaceNames.gate_iff i xs).mp
      refine ⟨rfl,?_⟩
      rw [PlaceNames.gate,fresh]
      rfl
    have grade : PlaceNames.mark i xs = true := rfl
    have lineage : PlaceNames.Ancestral i true :=
      (PlaceNames.ancestral_iff ready.2.1 true).mp rfl
    change (PlaceNames.derive i).contains (true,PlaceNames.attach i "aṇ") = true
    rw [List.contains_iff_mem,PlaceNames.derive_iff]
    exact ⟨xs,ready,grade ▸ PlaceNames.mark_iff i xs,rfl,rfl,.inl (.inl ⟨lineage,rfl⟩)⟩

def terminal (x : Input) (s : Host) (l : Last) :=
  background x s && (Belonging.grammar.outputs (relation x s)).contains
    (.perform 1 (.add (iast s.sounds) l.key))

def leading : Base → Object → Belonging.Ground
  | .family,.emblem => .clanName
  | .family,.possession => .collective
  | _,_ => .common

def prescribed : Base → Object → Last
  | .family,.possession => .vunj
  | _,_ => .an

private theorem prevails (x : Input) (h : Association x) (g : Belonging.Ground) :
    Belonging.Wins (relation x (received x.base)) g ↔ leading x.base x.object = g := by
  let y := relation x (received x.base)
  have found : Belonging.order.find? (Belonging.grant ⟨y,Belonging.preliminary y⟩) =
      some (leading x.base x.object) := by
    obtain ⟨b,o,i,j,r,s,t,l,e⟩ := x
    obtain ⟨rfl,rfl,_⟩ := h
    cases b <;> cases o <;> rfl
  rw [← Belonging.winner ⟨y,Belonging.preliminary y⟩
      ((Belonging.preliminary_iff y _).mp rfl),found,Option.some.injEq]

-- connects: Panini.Whole.PlaceNames | Panini.Whole.Belonging | terminal_iff | The generated gotra iñ defeats cha but its inherited aṇ is displaced by vuñ outside the emblem reading.
theorem terminal_iff (x : Input) (l : Last) :
    terminal x (received x.base) l = true ↔
      Association x ∧ l = prescribed x.base x.object := by
  rw [terminal,Bool.and_eq_true,List.contains_iff_mem,Belonging.complete]
  by_cases h : Association x
  · simp only [prior_offer x h,Belonging.Evidence,scope_iff,prevails x h,h,true_and,exists_eq_left]
    cases b : x.base <;> cases o : x.object <;> cases l <;>
      simp [Belonging.Realizes,Belonging.License,leading,prescribed,Last.key,relation]
  · simp [Belonging.Evidence,scope_iff,h]

abbrev Slot := Host × Last

def slots (x : Input) : List Slot :=
  (sources x).flatMap fun s =>
    ([Last.an,.vunj].filter (terminal x s)).map (s,·)

def Domain (x : Input) := Source x ∧ Association x

def slot (b : Base) (o : Object) : Slot := (received b,prescribed b o)

open scoped Classical in
theorem slots_eq (x : Input) :
    slots x = if Domain x then [slot x.base x.object] else [] := by
  rw [slots,sources_eq]
  by_cases p : Source x
  · rw [if_pos p]
    by_cases h : Association x
    · simp only [Domain,p,h,if_true,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.filter_cons,terminal_iff,true_and,slot]
      cases prescribed x.base x.object <;> rfl
    · simp [List.filter_cons,terminal_iff,h,Domain]
  · simp [p,Domain]

/-! ## Inflect every surviving grade -/

def words (s : Slot) : List (Mode × String) :=
  (stems s.1 (.outer s.2.affix)).flatMap fun p =>
    ((Nominal.grammar false).outputs ⟨iast p.2,.neuter,.nom,1⟩).map (p.1,·)

def Reading (s : Slot) (m : Mode) (w : String) :=
  ∃ z, Spelling s.1 (.outer s.2.affix) m z ∧
    ∃ h, Nominal.Licenses ⟨iast z,.neuter,.nom,1⟩ h w

-- connects: Panini.Certified.InitialGrade | Panini.Whole.Nominal | words_iff | Every winning grade must survive the same suffix boundary, transcription and ordinary neuter inflection.
theorem words_iff (s : Slot) (m : Mode) (w : String) :
    (m,w) ∈ words s ↔ Reading s m w := by
  simp only [words,List.mem_flatMap,List.mem_map,Prod.exists,Prod.mk.injEq,
    Nominal.words,stems_iff,Reading]
  constructor
  · rintro ⟨_,z,h,_,k,rfl,rfl⟩
    exact ⟨z,h,k⟩
  · rintro ⟨z,h,k⟩
    exact ⟨m,z,h,w,k,rfl,rfl⟩

/-- The inherited iñ alone makes the difference between the bellows
branches at the second grading. Neither possible outer affix begins in i. -/
theorem memory (b : Base) (l : Last) :
    Trigger (received b) (.outer l.affix) ↔ b = .family := by
  cases b <;> cases l <;> unfold Trigger <;> decide

def readings : Base → Object → List (Mode × String)
  | .paw,_ => [(.grade,"śvāpadam"),(.insert,"śauvāpadam")]
  | .bellows,_ => [(.insert,"śauvabhastram")]
  | .family,.emblem => [(.grade,"śvābhastram")]
  | .family,.possession => [(.grade,"śvābhastrakam")]

theorem paw_length (m : Mode) :
    stretch (received .paw) m =
      (if m = .insert then "SOvApada" else "SvApada").toList := by
  have lengthened : (B150.forms "Sva" (.member (received .paw).last)).contains "SvA" =
      true := by
    change (B150.forms "Sva" (.member "pada")).contains "SvA" = true
    rw [B150.attestedDogCompounds.2.2.1]
    rfl
  simp only [stretch,lengthened,if_true]
  cases m <;> rfl

-- connects: Panini.Batch.B150 | Panini.Whole.Nominal | words_eq | Length at the internal boundary of the paw compound is heard even on the inserted branch of the declined word.
theorem words_eq (b : Base) (o : Object) :
    words (slot b o) = readings b o := by
  have last : (received b).last = "pada" ↔ b = .paw := by cases b <;> decide
  simp only [words,slot,stems,List.filter_cons,accepts_iff,Allowed,last,memory]
  cases b <;> cases o <;>
    simp only [readings,not_true_eq_false,or_false,false_or,true_or,not_false_eq_true,
      if_true,if_false,List.filter_nil,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_nil,Nominal.agreement,List.append_nil,combine,paw_length] <;> rfl

def run (x : Input) : List ((Slot × Mode) × String) :=
  (slots x).flatMap fun s => (words s).map fun p => ((s,p.1),p.2)

theorem run_iff (x : Input) (s : Slot) (m : Mode) (w : String) :
    ((s,m),w) ∈ run x ↔ Domain x ∧ s = slot x.base x.object ∧ Reading s m w := by
  classical
  rw [run,slots_eq]
  by_cases h : Domain x
  · simp only [h,if_true,true_and,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.mem_map,Prod.exists,Prod.mk.injEq,words_iff]
    constructor
    · rintro ⟨_,_,k,⟨rfl,rfl⟩,rfl⟩
      exact ⟨rfl,k⟩
    · rintro ⟨rfl,k⟩
      exact ⟨m,w,k,⟨rfl,rfl⟩,rfl⟩
  · simp [h]

theorem continues (x : Input) (s : Slot) (h : s ∈ slots x) :
    ∃ m w, ((s,m),w) ∈ run x := by
  classical
  rw [slots_eq,List.mem_ite_nil_right,List.mem_singleton] at h
  obtain ⟨d,rfl⟩ := h
  have n : words (slot x.base x.object) ≠ [] := by
    rw [words_eq]
    cases x.base <;> cases x.object <;> decide
  obtain ⟨⟨m,w⟩,hm⟩ := List.exists_mem_of_ne_nil _ n
  exact ⟨m,w,(run_iff ..).mpr ⟨d,rfl,(words_iff ..).mp hm⟩⟩

def grammar : Pass Input (Slot × Mode) String where
  accepts := Domain
  allows x p w := Domain x ∧ p.1 = slot x.base x.object ∧ Reading p.1 p.2 w
  run := run
  checked x p w := run_iff x p.1 p.2 w
  progress := by
    classical
    intro x
    constructor
    · intro d
      have mem : slot x.base x.object ∈ slots x := by rw [slots_eq,if_pos d]; simp
      obtain ⟨m,w,k⟩ := continues x _ mem
      exact ⟨(_,m),w,(run_iff ..).mp k⟩
    · rintro ⟨_,_,d,_⟩
      exact d

def Evidence (x : Input) (w : String) :=
  Domain x ∧
    ((x.base = .paw ∧ (w = "śvāpadam" ∨ w = "śauvāpadam")) ∨
     (x.base = .bellows ∧ w = "śauvabhastram") ∨
     (x.base = .family ∧ x.object = .emblem ∧ w = "śvābhastram") ∨
     (x.base = .family ∧ x.object = .possession ∧ w = "śvābhastrakam"))

-- connects: Panini.Whole.Belonging | Panini.Certified.InitialGrade | complete | The surviving relational suffix and the actual iñ lineage jointly determine the entire set of words.
-- connects: Panini.Whole.Descendant | Panini.Whole.Nominal | complete | The first grant is still detectable in the neuter nominative even when its vowel has disappeared.
theorem complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Evidence x w := by
  have characterized : w ∈ grammar.outputs x ↔
      Domain x ∧ ∃ m, (m,w) ∈ words (slot x.base x.object) := by
    rw [grammar.realizes]
    change (∃ p : Slot × Mode, Domain x ∧ p.1 = slot x.base x.object ∧
        Reading p.1 p.2 w) ↔ _
    constructor
    · rintro ⟨⟨s,m⟩,d,h,k⟩
      change s = slot x.base x.object at h
      subst s
      exact ⟨d,m,(words_iff ..).mpr k⟩
    · rintro ⟨d,m,k⟩
      exact ⟨(_,m),d,rfl,(words_iff ..).mp k⟩
  rw [characterized]
  rw [words_eq]
  cases b : x.base <;> cases o : x.object <;> simp [Evidence,b,o,readings,exists_or]

theorem progress (x : Input) : Domain x ↔ grammar.run x ≠ [] := grammar.productive x

/-- All passes are structurally finite. One possible inner attachment,
one terminal winner and two grade tests, each with a singleton ending. -/
theorem bounded (x : Input) : (grammar.outputs x).length ≤ 2 := by
  classical
  change ((run x).map Prod.snd).length ≤ 2
  rw [List.length_map,run,slots_eq]
  split
  · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_map,words_eq]
    cases x.base <;> cases x.object <;> decide
  · decide

theorem examples :
    grammar.outputs {base := .paw} = ["śvāpadam","śauvāpadam"] ∧
    grammar.outputs {base := .bellows} = ["śauvabhastram"] ∧
    grammar.outputs {base := .family,object := .emblem} = ["śvābhastram"] ∧
    grammar.outputs {base := .family} = ["śvābhastrakam"] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {base := .family,governor := 3} = [] ∧
    grammar.outputs {base := .paw,sense := .sequence} = [] ∧
    grammar.outputs {base := .family,object := .emblem,conveyed := []} = [] ∧
    grammar.outputs {base := .paw,earlier := [(1,⟨1,92⟩)]} = [] ∧
    stems {received .family with line := none} (.outer .an) =
      [(.insert,"SOvABastra".toList)] ∧
    stems (received .family) (.outer .an) = [(.grade,"SvABastra".toList)] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.DogGrade
