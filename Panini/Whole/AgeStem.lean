import Panini.Certified.Feminines
import Panini.Certified.FeminineDerivations
import Panini.Certified.Quantity
import Panini.Certified.ItMarkers
import Panini.Whole.Pass

/-!
# A feminine ending chosen under one school, carried through marker loss

The input is an analysed simple nominal with one terminal history. The
unaccented IAST word is also its lexical citation. The identity, residue,
markers, subordination and survival of the terminal contributor are
supplied once. A deleted contributor cannot furnish the patronymic
identity. Analyses of descent and of direct age reference are separate.
A missing school requests both readings and retains the school in each
trace, even when the results agree.

This slice compares 4.1.15–20 with the ordinary 4.1.4 alternative. The
ajādi flag concerns age lexemes such as bāla and vatsa. The lexicon and
the accuracy of the original derivation are premises. Compound interiors,
multiple terminal contributors, independent later lexical grants and
competing prohibitions are outside the slice. We exclude avaṭa descent
because the other school's cāp in 4.1.75 needs separate treatment.
The output keeps the unchanged input and the marked suffixes with their
individual residues at 1.3.9, before 7.1.2, stem changes, accent or sandhi.

Kāśikā and Nyāsa on the two affixes, the taddhita designation reopening
stem formation, and the contrast of the two schools
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.17.htm
Kāśikā on the obligatory group and the exceptions to ṭāp and ṅīp
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.18.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.19.htm
Nyāsa on nonfinal age, contextual age, kanya and ajādi
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.20.htm
The terminal test uses the twelve-term reading of Sources.exactTwelve.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.15.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.16.htm
-/

namespace Panini.Whole.AgeStem
open Certified FeminineDerivations
open Feminines (Stem Offer Principal Feminine Ends Patronymic)
open Batch.B008 (Phone Piece oral)

inductive Reading where
  | child (source : String)
  | age (timing : Early.Age) (ajadi : Bool)
  deriving DecidableEq

structure Input where
  word : String
  terminal : Sources.Entry := ⟨.nominal, [], false, true⟩
  reading : Reading := .age .unrelated false
  school : Option Bool := none
  basis : Feminines.Basis := .stem
  gender : Batch.B063.Gender := .feminine

def timing (x : Input) : Early.Age :=
  match x.reading with
  | .child _ => .unrelated
  | .age t _ => t

def stem (x : Input) (e : Bool) : Stem :=
  { word := x.word, citation := x.word, basis := x.basis, gender := x.gender
    subordinate := x.terminal.subordinate, eastern := e
    suffixName := match x.terminal.origin with
      | .suffix key _ => if x.terminal.contributesFinal then key else ""
      | _ => ""
    source := match x.reading with | .child key => key | _ => ""
    offspring := match x.reading with | .child _ => true | _ => false
    classes := match x.reading with | .age _ true => [.ajadi] | _ => [] }

/-- The lexicon chooses a division of life with at least two stages. -/
def inScope (x : Input) : Bool :=
  match x.reading with
  | .child key => key != "avaṭa"
  | .age (.lexical i n) _ => decide (2 ≤ n ∧ i < n)
  | _ => true

def Scope (x : Input) : Prop :=
  match x.reading with
  | .child key => key ≠ "avaṭa"
  | .age (.lexical i n) _ => 2 ≤ n ∧ i < n
  | _ => True

theorem scope_iff (x : Input) : inScope x ↔ Scope x := by
  cases h : x.reading with
  | child key => simp [Scope,inScope,h]
  | age a b => cases a <;> simp [Scope,inScope,h]

/-! Evidence on one *shared* support. The exceptional history in 19
includes āsuri, for which the ordinary short-a route need not exist. -/

def Family (s : Stem) : Prop :=
  Principal s ∧ s.offspring ∧
    ((s.source = "kuru" ∧ s.suffixName = "ṇya") ∨
     (s.source = "maṇḍūka" ∧ s.suffixName = "aṇ") ∨
     (s.source = "asura" ∧ s.suffixName = "iñ"))

def Exceptional (s : Stem) : Prop :=
  (Patronymic s ∧ s.eastern) ∨
  (Patronymic s ∧ (Early.Lohita s.source ∨ s.source = "śakala")) ∨ Family s

def Strong (x : Input) (s : Stem) : Prop :=
  (Feminine s ∧ Ends s 'a' ∧ Sources.gives x.terminal) ∨
  Patronymic s ∨
  (Feminines.Gana.ajadi ∉ s.classes ∧ Principal s ∧ Ends s 'a' ∧
    s.citation ≠ "kanya" ∧ ∃ i n, timing x = .lexical i n ∧ i + 2 ≤ n)

def Ordinary (s : Stem) : Prop :=
  Feminine s ∧ (Feminines.Gana.ajadi ∈ s.classes ∨ Ends s 'a')

def exceptional (s : Stem) : Bool :=
  let q : Feminines.Query := ⟨s,s.word,.taddhitaSpha⟩
  Feminines.run Feminines.east q || Feminines.run Early.allSchools q ||
    Feminines.run Feminines.three q

def strong (x : Input) (s : Stem) : Bool :=
  let a := (s.word,Offer.ngip)
  Sources.twelve ⟨s,[x.terminal],a⟩ || Feminines.run Feminines.patronymic ⟨s,a⟩ ||
    (!s.classes.contains .ajadi && Early.young ⟨s,timing x,a⟩)

def ordinary (s : Stem) : Bool :=
  Feminines.run Feminines.regularA ⟨s,s.word,.tap⟩

theorem exceptional_iff (s : Stem) : exceptional s ↔ Exceptional s := by
  simp [exceptional,Feminines.exactEast.iff_spec,Early.exactLohita.iff_spec,
    Feminines.exactLineages.iff_spec,Feminines.eastSpec,Early.universal,
    Feminines.threeSpec,Feminines.Puts,Exceptional,Family,or_assoc]

theorem strong_iff (x : Input) (s : Stem) : strong x s ↔ Strong x s := by
  simp [strong,Sources.exactTwelve.iff_spec,Feminines.exactYanj.iff_spec,
    Early.exactAge.iff_spec,Sources.twelveSpec,Feminines.patronymicSpec,
    Early.youngSpec,Feminines.Puts,Strong,or_assoc]

theorem ordinary_iff (s : Stem) : ordinary s ↔ Ordinary s := by
  simp [ordinary,Feminines.exactTap.iff_spec,Feminines.regularASpec,Feminines.Puts,Ordinary]

inductive Choice where
  | tap | ngip | spha
  deriving DecidableEq, Repr

def Wins (x : Input) (s : Stem) : Choice → Prop
  | .spha => Exceptional s
  | .ngip => Strong x s ∧ ¬ Exceptional s
  | .tap => Ordinary s ∧ ¬ Strong x s ∧ ¬ Exceptional s

def choose (x : Input) (s : Stem) : Option Choice :=
  if exceptional s then some .spha
  else if strong x s then some .ngip
  else if ordinary s then some .tap else none

theorem wins_iff (x : Input) (s : Stem) (k : Choice) :
    choose x s = some k ↔ Wins x s k := by
  cases k <;> simp only [choose,Wins,← exceptional_iff,← strong_iff,← ordinary_iff] <;>
    cases exceptional s <;> cases strong x s <;> cases ordinary s <;> decide

theorem support (x : Input) (s : Stem) :
    (∃ k, Wins x s k) ↔ Ordinary s ∨ Family s := by
  constructor
  · rintro ⟨k,h⟩
    have fromY (hy : Patronymic s) : Ordinary s :=
      ⟨hy.1.1,Or.inr hy.2.2.2⟩
    cases k with
    | tap => exact Or.inl h.1
    | ngip =>
      rcases h.1 with ⟨f,a,_⟩ | p | ⟨_,pr,a,_⟩
      · exact Or.inl ⟨f,Or.inr a⟩
      · exact Or.inl (fromY p)
      · exact Or.inl ⟨pr.1,Or.inr a⟩
    | spha =>
      rcases h with ⟨p,_⟩ | ⟨p,_⟩ | f
      · exact Or.inl (fromY p)
      · exact Or.inl (fromY p)
      · exact Or.inr f
  · intro h
    by_cases e : Exceptional s
    · exact ⟨.spha,e⟩
    rcases h with o | f
    · by_cases g : Strong x s
      · exact ⟨.ngip,g,e⟩
      · exact ⟨.tap,o,g,e⟩
    · exact (e (Or.inr (Or.inr f))).elim

def schools (x : Input) :=
  match x.school with | some e => [e] | none => [false,true]

def Heard (x : Input) (e : Bool) := x.school = none ∨ x.school = some e

theorem heard_iff (x : Input) (e : Bool) : e ∈ schools x ↔ Heard x e := by
  cases h : x.school <;> cases e <;> simp [schools,Heard,h,eq_comm]

abbrev Pending := String × Choice

def Licensed (x : Input) (e : Bool) (p : Pending) :=
  Scope x ∧ Heard x e ∧ p.1 = x.word ∧ Wins x (stem x e) p.2

def Admitted (x : Input) := Scope x ∧
  ∃ e, Heard x e ∧ (Ordinary (stem x e) ∨ Family (stem x e))

def propose (x : Input) : List (Bool × Pending) :=
  if inScope x then (schools x).flatMap fun e =>
    (choose x (stem x e)).toList.map fun k => (e,x.word,k)
  else []

theorem proposed (x : Input) (e : Bool) (p : Pending) :
    (e,p) ∈ propose x ↔ Licensed x e p := by
  rcases p with ⟨w,k⟩
  simp only [propose,Licensed,List.mem_ite_nil_right,List.mem_flatMap,List.mem_map,
    scope_iff,heard_iff,Option.mem_toList,Option.mem_def,wins_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨ok,d,h,k',hw,rfl,rfl,rfl⟩
    exact ⟨ok,h,rfl,hw⟩
  · rintro ⟨ok,h,rfl,hw⟩
    exact ⟨ok,e,h,k,hw,rfl,rfl,rfl⟩

def select : Pass Input Bool Pending where
  accepts := Admitted
  allows := Licensed
  run := propose
  checked := proposed
  progress := by
    intro x
    constructor
    · rintro ⟨ok,e,h,w⟩
      obtain ⟨k,hk⟩ := (support x _).mpr w
      exact ⟨e,(x.word,k),ok,h,rfl,hk⟩
    · rintro ⟨e,p,ok,h,_,hk⟩
      exact ⟨ok,e,h,(support x _).mp ⟨p.2,hk⟩⟩

/-! The second pass receives the selected base and *one* primary
instruction. Only the secondary affix can reopen the stem and contribute
the initial ṣ. In particular the ṣ at the end of ṅīṣ is never recycled. -/

inductive Affix where
  | tap | ngip | spha | ngis
  deriving DecidableEq, Repr

def initial : Choice → Affix
  | .tap => .tap
  | .ngip => .ngip
  | .spha => .spha

def ttSound := Phone.c (.stop .retroflex .voiceless)
def ngSound := Phone.c (.stop .velar .nasal)
def pSound := Phone.c (.stop .labial .voiceless)
def ph := Phone.c (.stop .labial .voicelessAsp)

def teaching : Affix → List Phone
  | .tap => [ttSound,oral .aa,pSound]
  | .ngip => [ngSound,oral .ii,pSound]
  | .spha => [.c .ss,ph,oral .a]
  | .ngis => [ngSound,oral .ii,.c .ss]

def domain (a : Affix) : Batch.B008.Domain := .affix (a == .spha) false
def pieces (a : Affix) := Batch.B008.analyse (domain a) (teaching a)
def audible (a : Affix) := (pieces a).flatMap Piece.overt

def instruction (a : Affix) : ItMarkers.Site :=
  { domain := domain a, text := teaching a, pos := 0, span := [.c .ss] }

/-- Neither a lexical key nor a meaning is consulted for terminal affixes. -/
def extension (a : Affix) : Quantity.Expression :=
  ⟨⟨[],[]⟩,0,.terminal (if a == .spha then .taddhita else .other)⟩

def spell : Phone → String
  | .c (.stop .labial .voicelessAsp) => "ph"
  | .v .a _ _ => "a"
  | .v .aa _ _ => "ā"
  | .v .ii _ _ => "ī"
  | _ => ""

def successor (w : String) (a : Affix) : ClassTerms.Lexicon :=
  let u := w ++ String.join ((audible a).map spell)
  let markers := if (pieces a).contains (.marker (.c .ss)) then ['ṣ'] else []
  let s : Stem :=
    {word := u, citation := u, basis := if Quantity.extended (extension a) then .stem else .other,
      terminal := [⟨.affix,markers⟩]}
  ⟨s,[],u,.ngis⟩

def continueAfter (w : String) (a : Affix) :=
  ItMarkers.affixStart ItMarkers.ssOnly (instruction a) &&
  Quantity.extended (extension a) && ClassTerms.marked (successor w a)

def Further (w : String) (a : Affix) : Prop :=
  ItMarkers.startSpec (fun _ c => c = .ss) (instruction a) ∧
    Quantity.stem (extension a) ∧ ClassTerms.markedSpec (successor w a)

theorem further_iff (w : String) (a : Affix) : continueAfter w a ↔ Further w a := by
  simp [continueAfter,Further,ItMarkers.exactSs.iff_spec,Quantity.exactExtendedStem.iff_spec,
    ClassTerms.exactMarked.iff_spec,and_assoc]

/-- This uses the citation of the newly added affix. The exception
daṃṣṭra cannot be that affix, independently of the earlier stem. -/
theorem only_spha (w : String) (a : Affix) : Further w a ↔ a = .spha := by
  rw [← further_iff]
  cases a with
  | tap | ngip | ngis => exact iff_of_false Bool.false_ne_true (by decide)
  | spha =>
    have neq : w ++ "pha" ≠ "daṃṣṭra" := by
      intro h
      have e := congrArg String.toList h
      change w.toList ++ "pha".toList = "daṃṣṭra".toList at e
      have suffix : "pha".toList <:+ "daṃṣṭra".toList := ⟨w.toList,e⟩
      have := List.isSuffixOf_iff_suffix.mpr suffix
      exact Bool.false_ne_true this
    change (true && true && ClassTerms.marked
      ⟨{word := w ++ "pha", citation := w ++ "pha", terminal := [⟨.affix,['ṣ']⟩]},
        [],w ++ "pha",.ngis⟩) = true ↔ _
    simp [ClassTerms.marked,Feminines.main,Feminines.fem,neq]

abbrev Segment := Affix × List Phone
abbrev Output := String × List Segment
abbrev Logs := List (List Piece)

def Emission (a : Affix) (l : List Piece) (r : Segment) : Prop :=
  l = pieces a ∧ r.1 = a ∧ l.flatMap Piece.original = teaching a ∧
    ItMarkers.deletionSpec ⟨l.map ItMarkers.block,r.2⟩

theorem emitted (a : Affix) (l : List Piece) (r : Segment) :
    Emission a l r ↔ l = pieces a ∧ r = (a,audible a) := by
  rcases r with ⟨b,u⟩
  have er : ItMarkers.deletionSpec ⟨(pieces a).map ItMarkers.block,u⟩ ↔ u = audible a := by
    rw [← ItMarkers.exactDeletion.iff_spec]
    have lost : ((pieces a).map ItMarkers.block).any
        (fun b => b.overt.isEmpty) = true := by cases a <;> rfl
    have body : ((pieces a).map ItMarkers.block).flatMap ItMarkers.Block.overt =
        audible a := by cases a <;> rfl
    simp [ItMarkers.erase,lost,body,eq_comm]
  constructor
  · rintro ⟨rfl,rfl,_,h⟩
    exact ⟨rfl,Prod.ext rfl (er.mp h)⟩
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,(Prod.mk.inj h).1,Batch.B008.reconstruction _ _,er.mpr (Prod.mk.inj h).2⟩

def Follows (pending : Pending) (logs : Logs) (o : Output) :=
  let a := initial pending.2
  (¬ Further pending.1 a ∧ ∃ l r, Emission a l r ∧ logs = [l] ∧ o = (pending.1,[r])) ∨
  (Further pending.1 a ∧ ∃ l r m t, Emission a l r ∧ Emission .ngis m t ∧
    logs = [l,m] ∧ o = (pending.1,[r,t]))

def write (pending : Pending) : Logs × Output :=
  let a := initial pending.2
  let r := (a,audible a)
  if continueAfter pending.1 a then
    ([pieces a,pieces .ngis],pending.1,[r,(.ngis,audible .ngis)])
  else ([pieces a],pending.1,[r])

theorem follow_iff (p : Pending) (logs : Logs) (o : Output) :
    (logs,o) = write p ↔ Follows p logs o := by
  by_cases h : Further p.1 (initial p.2) <;>
    simp [write,Follows,further_iff,h,emitted,and_assoc]

def realize : Pass Pending Logs Output where
  accepts _ := True
  allows := Follows
  run p := [write p]
  checked p l o := (List.mem_singleton).trans (follow_iff p l o)
  progress p := iff_of_true trivial
    ⟨(write p).1,(write p).2,(follow_iff _ _ _).mp rfl⟩

def derive := select.chain realize (by intro _ _ _ _; trivial)

-- connects: Panini.Certified.Feminines | Panini.Certified.FeminineDerivations | complete | Terminal evidence, age and lineage compete on one analysis and the selected instruction alone supplies the next affix history.
-- connects: Panini.Certified.Quantity | Panini.Certified.ItMarkers | complete | For the selected secondary affix its taddhita status licenses the new base and the original ṣ persists as a marker through deletion.
theorem complete (x : Input) (e : Bool) (p : Pending) (logs : Logs) (o : Output) :
    ((e,p,logs),o) ∈ derive.run x ↔ Licensed x e p ∧ Follows p logs o :=
  derive.checked _ _ _

/-- Independent target at the marker-loss boundary. In particular ṣpha
alone and ṣpha followed by ṅīp are both excluded. -/
def visible (w : String) : Choice → Output
  | .tap => (w,[(.tap,[oral .aa])])
  | .ngip => (w,[(.ngip,[oral .ii])])
  | .spha => (w,[(.spha,[ph,oral .a]),(.ngis,[oral .ii])])

theorem boundary (p : Pending) : (write p).2 = visible p.1 p.2 := by
  rcases p with ⟨w,k⟩
  simp only [write,further_iff,only_spha]
  cases k <;> rfl

-- connects: Panini.Certified.FeminineDerivations | Panini.Certified.ItMarkers | outcomes | Characterize every returned affix chain and all surviving phones directly by evidence on the original nominal.
theorem outcomes (x : Input) (o : Output) :
    o ∈ derive.outputs x ↔ Scope x ∧ ∃ e, Heard x e ∧
      ∃ k, Wins x (stem x e) k ∧ o = visible x.word k := by
  rw [derive.realizes]
  constructor
  · rintro ⟨⟨e,⟨u,k⟩,logs⟩,⟨ok,h,equ,hk⟩,post⟩
    change u = x.word at equ
    subst u
    have eq := (follow_iff (x.word,k) logs o).mpr post
    exact ⟨ok,e,h,k,hk,(congrArg Prod.snd eq).trans (boundary _)⟩
  · rintro ⟨ok,e,h,k,hk,rfl⟩
    let p : Pending := (x.word,k)
    refine ⟨(e,p,(write p).1),⟨ok,h,rfl,hk⟩,?_⟩
    apply (follow_iff p _ _).mp
    exact Prod.ext rfl (boundary p).symm

theorem observed (x : Input) (k : Choice) :
    visible x.word k ∈ derive.outputs x ↔ Scope x ∧ ∃ e, Heard x e ∧ Wins x (stem x e) k := by
  rw [outcomes]
  have inj (j : Choice) : visible x.word k = visible x.word j ↔ k = j := by
    cases k <;> cases j <;> simp [visible]
  simp only [inj,exists_eq_right']

theorem one_per_school (x : Input) (e : Bool) (p q : Pending)
    (ls ms : Logs) (o u : Output) (a : ((e,p,ls),o) ∈ derive.run x)
    (b : ((e,q,ms),u) ∈ derive.run x) : p = q ∧ ls = ms ∧ o = u := by
  obtain ⟨⟨_,_,hp,k⟩,a'⟩ := (complete _ _ _ _ _).mp a
  obtain ⟨⟨_,_,hq,j⟩,b'⟩ := (complete _ _ _ _ _).mp b
  have eq : p = q := Prod.ext (hp.trans hq.symm)
    (Option.some.inj (((wins_iff _ _ _).mpr k).symm.trans ((wins_iff _ _ _).mpr j)))
  subst q
  exact ⟨rfl,Prod.mk.inj (((follow_iff _ _ _).mpr a').trans ((follow_iff _ _ _).mpr b').symm)⟩

/-- An unresolved school changes the actual chain precisely on the
ordinary patronymic yañ histories outside the compulsory group. -/
theorem school_split (x : Input) :
    (visible x.word .ngip ∈ derive.outputs x ∧ visible x.word .spha ∈ derive.outputs x) ↔
      Scope x ∧ x.school = none ∧ Patronymic (stem x false) ∧
        ¬ (Early.Lohita (stem x false).source ∨ (stem x false).source = "śakala") := by
  rw [observed,observed]
  let s := stem x false
  have rule (e : Bool) : Exceptional (stem x e) ↔
      (Patronymic s ∧ e) ∨ (Patronymic s ∧
        (Early.Lohita s.source ∨ s.source = "śakala")) ∨ Family s := Iff.rfl
  constructor
  · rintro ⟨⟨ok,e,he,_,no⟩,⟨_,d,hd,yes⟩⟩
    rw [rule e] at no
    change Exceptional (stem x d) at yes
    rcases (rule d).mp yes with ⟨pat,ed⟩ | must
    · have unset : x.school = none := by
        rcases he with h | h
        · exact h
        rcases hd with g | g
        · exact g
        exact (no (Or.inl ⟨pat,(Option.some.inj (h.symm.trans g)).trans ed⟩)).elim
      exact ⟨ok,unset,pat,fun fixed => no (Or.inr (Or.inl ⟨pat,fixed⟩))⟩
    · exact (no (Or.inr must)).elim
  · rintro ⟨ok,unset,pat,outside⟩
    have other : ¬ Family s := by
      have key : s.suffixName = "yañ" := pat.2.2.1
      simp [Family,key]
    refine ⟨⟨ok,false,Or.inl unset,Or.inr (Or.inl pat),?_⟩,
      ⟨ok,true,Or.inl unset,(rule true).mpr (Or.inl ⟨pat,rfl⟩)⟩⟩
    rw [rule false]
    rintro (⟨_,bad⟩ | ⟨_,bad⟩ | bad)
    · exact Bool.false_ne_true bad
    · exact outside bad
    · exact other bad

/-- All scans and lists are structural. There are at most two school
readings, one winner in each and at most two three-phone affix scans.
No new round is started after the second suffix. -/
theorem bounded (x : Input) :
    (derive.outputs x).length ≤ 2 ∧ ∀ o ∈ derive.outputs x, o.2.length ≤ 2 := by
  constructor
  · have count (ps : List Pending) : (ps.flatMap realize.outputs).length = ps.length := by
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        rw [List.flatMap_cons,List.length_append,ih]
        change 1 + ps.length = ps.length + 1
        omega
    unfold derive
    rw [Pass.outputs_chain,count]
    simp only [Pass.outputs,List.length_map]
    change (propose x).length ≤ 2
    unfold propose
    split
    · cases h : x.school with
      | some e =>
        simp only [schools,h,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_map]
        cases choose x (stem x e) <;> exact Nat.le_of_ble_eq_true rfl
      | none =>
        simp only [schools,h,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
          List.length_map]
        cases choose x (stem x false) <;> cases choose x (stem x true) <;>
          exact Nat.le_of_ble_eq_true rfl
    · decide
  · intro o h
    obtain ⟨_,_,_,k,_,rfl⟩ := (outcomes _ _).mp h
    cases k <;> exact Nat.le_of_ble_eq_true rfl

theorem productive (x : Input) :
    derive.outputs x ≠ [] ↔ Scope x ∧
      (Ordinary (stem x false) ∨ Family (stem x false)) := by
  simp only [Pass.outputs,ne_eq,List.map_eq_nil_iff,← Pass.productive]
  change Admitted x ↔ _
  constructor
  · rintro ⟨ok,e,_,h⟩
    exact ⟨ok,h⟩
  · rintro ⟨ok,h⟩
    cases school : x.school with
    | none => exact ⟨ok,false,Or.inl school,h⟩
    | some e => exact ⟨ok,e,Or.inr school,h⟩

/-! Worked analyses. Duplicate lists here record agreement of the two
schools. The contrasts change a single feature wherever possible. -/

private def yanj (w key : String) : Input :=
  { word := w, reading := .child key, terminal := ⟨.suffix "yañ" "ya",['ñ'],false,true⟩ }

private def manduka : Input :=
  { word := "māṇḍūka", reading := .child "maṇḍūka",
    terminal := ⟨.suffix "aṇ" "a",['ṇ'],false,true⟩, school := some false }

private def stage (w : String) (t : Early.Age) (ajadi := false) : Input :=
  { word := w, reading := .age t ajadi, school := some false }

theorem histories :
    derive.outputs (yanj "gārgya" "garga") = [visible "gārgya" .ngip,visible "gārgya" .spha] ∧
    derive.outputs (yanj "śākalya" "śakala") = [visible "śākalya" .spha,visible "śākalya" .spha] ∧
    derive.outputs {yanj "dvaipya" "dvīpa" with
      reading := .age .unrelated false, school := some true} = [visible "dvaipya" .tap] ∧
    derive.outputs
      {word := "sauparṇeya", terminal := ⟨.suffix "ḍhak" "ḍha",['k'],false,true⟩,
       school := some true} = [visible "sauparṇeya" .ngip] ∧
    derive.outputs
      {word := "āsuri", reading := .child "asura",
       terminal := ⟨.suffix "iñ" "i",['ñ'],false,true⟩,
       school := some false} = [visible "āsuri" .spha] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The aṇ ground is active. Descent displaces it and only that
reading produces the two-affix sequence. -/
theorem manduka_override :
    strong manduka (stem manduka false) = true ∧
    derive.outputs manduka = [visible "māṇḍūka" .spha] ∧
    derive.outputs {manduka with reading := .age .unrelated false} =
      [visible "māṇḍūka" .ngip] ∧
    ("māṇḍūka",[(.spha,[ph,oral .a])]) ∉ derive.outputs manduka :=
  ⟨rfl,rfl,rfl,by decide⟩

theorem age_controls :
    derive.outputs (stage "vadhūṭa" (.lexical 1 3)) = [visible "vadhūṭa" .ngip] ∧
    derive.outputs (stage "vṛddha" (.lexical 2 3)) = [visible "vṛddha" .tap] ∧
    derive.outputs (stage "bāla" (.lexical 0 3) true) = [visible "bāla" .tap] ∧
    derive.outputs (stage "kanya" (.lexical 0 3)) = [visible "kanya" .tap] ∧
    derive.outputs (stage "uttānaśaya" .contextual) = [visible "uttānaśaya" .tap] ∧
    derive.outputs (stage "śiśu" (.lexical 0 3)) = [] ∧
    derive.outputs (stage "vadhūṭa" (.lexical 3 3)) = [] ∧
    derive.outputs {manduka with gender := .masculine} = [] ∧
    derive.outputs (yanj "āvaṭya" "avaṭa") = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.AgeStem
