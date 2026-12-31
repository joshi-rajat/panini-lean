import Panini.Whole.ThalIt
import Panini.Whole.GhuScope
import Panini.Whole.Agreement
import Panini.Certified.Tense
import Panini.Certified.StemEndings

/-!
# When the perfect loses a syllable before thal

The two stems in ThalIt are input data there. Here neither stem is
supplied. At an ordinary agentive event with the parasmaipada reading
available, derive the perfect thal seat from time, perception, pronoun
reference and count. Select the iṭ possibilities, reduce the first
occurrence, decide whether that entire occurrence disappears together
with e-substitution, then accent the surviving word. In particular a
single seṭ exponent of rāj has two different accent inventories.

Scope is direct unprefixed śak (svādi, ability), nad (sound), rāj (shine)
and vam (eject). Use only these normalized roots in ordinary speech,
one expressed role with at most one associated pronoun, both schools at
thal, no exceptional discourse or intervening suffix, and no independent
voice competition. The lexical comparison at tās is fixed before contact.
In this inventory shortening and retention of the first consonant finish
the copy. The k of śaśak + tha survives. Word accent precedes sentence
lowering and dependent svarita. Spelling is SLP1, split at the ending
with iṭ counted on its side. The pitch combinations are predictions.

Kāśikā 3.2.115, 3.4.82 and 7.2.63 for liṭ, the ordered replacements
and the two treatments before thal. For copy reduction see CopyStem.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.82.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.63.htm

Kāśikā 6.4.121 gives śekitha, Laghu there neditha and naditā.
The Hyderabad paradigm gives śaktā and both śekitha and śaśaktha.
Kāśikā 6.4.125 gives rejitha and rarājitha, 126 gives vavamitha.
Follow the latter prohibition strictly in this model. Monier-Williams
also records vemitha, so exclusion here is specific to this reading.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.121.htm
* https://sanskrit.uohyd.ac.in/cgi-bin/scl/skt_gen/verb/verb_gen.cgi?encoding=WX&prayoga_paxI=karwari-parasmEpaxI&upasarga=-&vb=Sak3_SakLz_svAxiH_SakwO
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.125.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.126.htm
* https://ashtadhyayi.com/dhatu/1.956 (rājitā)
* https://tripura.io/word/vam/ (vamitā and the wider usage)
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
  Kāśikā 6.1.193, 196 on the preceding vowel and three further sites.
-/

namespace Panini.Whole.PerfectLoss
open Batch Certified Grammar
open B132 (Pattern acute nuclei)
open StemEndings (Text)

inductive Root where
  | sak | nad | raj | vam
  deriving DecidableEq, Repr

def Root.edges : Root → B123.C × B123.C
  | .sak => (.sh,.k)
  | .nad => (.n,.d)
  | .raj => (.r,.j)
  | .vam => (.v,.m)

def Root.vowel (r : Root) : B123.V := if r == .raj then .aa else .a
def Root.onset (r : Root) := B175.code (CopyStem.consSound r.edges.1)
def Root.middle (r : Root) := GhuScope.code (CopyStem.vowel r.vowel)
def Root.coda (r : Root) := B175.code (CopyStem.consSound r.edges.2)
def Root.body (r : Root) : Text := [r.onset,r.middle,r.coda]
def Root.host (r : Root) : B123.Host := .one ⟨[r.edges.1],r.vowel,[r.edges.2]⟩
def Root.comparison (r : Root) : List Text :=
  [if r == .sak then "tAs".toList else "itAs".toList]

def perfect : CopyStem.Context := {outside := .lit}

def copies (r : Root) : List Text :=
  (CopyStem.pipeline.run (perfect,.root 0 r.host)).map fun z =>
    z.1.2.2.2.map GhuScope.code

theorem single_copy (r : Root) : copies r = [[r.onset,'a']] := by
  have ok : CopyStem.Licensed perfect := .inr ⟨rfl,.inl (.inl rfl)⟩
  rw [copies,CopyStem.progress perfect 0 r.host ok]
  cases r <;> rfl

/-- The projection is made on the edit of the sole actual history. -/
def first (r : Root) : Text := (copies r).flatten

theorem first_eq (r : Root) : first r = [r.onset,'a'] := by
  simp [first,single_copy]

inductive Edit where
  | keep | contract
  deriving DecidableEq, Repr

def base (r : Root) : Edit → Text
  | .keep => first r ++ r.body
  | .contract => [r.onset,'e',r.coda]

def stem (r : Root) (d : Edit) : ThalIt.Stem :=
  ⟨String.mk (base r d),by
    cases d <;> simp only [base,first_eq] <;> cases r <;> decide⟩

structure Event where
  root : Root
  time : Tense.Calendar
  token : Nat
  perceived : List Nat
  actor : Personal.Party
  pronoun : Option B018.Associate

def Domain (x : Event) :=
  x.token ∉ x.perceived ∧ Tense.Earlier x.time ∧
  B018.agree x.actor.id x.pronoun = .madhyama ∧ x.actor.count = 1

def scene (x : Event) : Tense.Scene :=
  {event := x.token, perceptions := x.perceived, time := x.time, result := .give .lit}

/-- The insertion tests read only citation, gaṇa and comparison. Both
fields start at the unrevised copy. The final boundary is built afresh. -/
def question (r : Root) (a : Personal.Agreement) : ThalIt.Input :=
  {cell := {Origin.cell a .parasmai with mode := .lit}, root := String.mk r.body,
   gana := if r == .sak then 5 else 1, tas := r.comparison,
   plain := stem r .keep, withIt := stem r .keep}

def second : Personal.Agreement := ⟨.madhyama,.eka⟩

def starts (x : Event) :=
  Tense.perfect (scene x) &&
  (Personal.controller x.actor x.pronoun).any fun a => ThalIt.enter (question x.root a)

theorem second_iff (r : Root) (a : Personal.Agreement) :
    ThalIt.enter (question r a) = true ↔ a = second := by
  have ok : (question r a).root ≠ "" ∧ (question r a).root ∉ ThalIt.excluded := by
    change String.mk r.body ≠ "" ∧ String.mk r.body ∉ ThalIt.excluded
    cases r <;> decide
  rw [ThalIt.enter_iff,ThalIt.Domain,and_iff_left ok]
  dsimp only [question]
  rcases a with ⟨p,n⟩
  cases p <;> cases n <;> decide

-- connects: Panini.Certified.Tense | Panini.Whole.ThalIt | starts_iff | The evidence for the perfect and the counted controller must reach the same thal cell.
theorem starts_iff (x : Event) : starts x = true ↔ Domain x := by
  have seat : ((Personal.controller x.actor x.pronoun).any fun a =>
      ThalIt.enter (question x.root a)) = true ↔
      Personal.controller x.actor x.pronoun = some second := by
    cases Personal.controller x.actor x.pronoun <;> simp [second_iff]
  rw [starts,Bool.and_eq_true,seat,Tense.exactPerfect.iff_spec,second,
    Personal.controller_iff]
  simp [Tense.PerfectLaw,Tense.Indirect,scene,Domain,Personal.CountFits,and_assoc,eq_comm]

inductive Ending where
  | plain | augmented
  deriving DecidableEq, Repr

def Ending.text : Ending → Text
  | .plain => ThalIt.bare
  | .augmented => ThalIt.short

def Offered (r : Root) (s : Ending) := s = .augmented ∨ r = .sak

def endings (r : Root) :=
  [Ending.plain,.augmented].filter fun s => ThalIt.grant (question r second) s.text

theorem grant_iff (r : Root) (s : Ending) :
    ThalIt.grant (question r second) s.text = true ↔ Offered r s := by
  let i := question r second
  have p : ThalIt.PlainOK i ↔ r = .sak := by
    have cmp : ThalIt.Comparison i ↔ r = .sak := by
      change (r.comparison ≠ [] ∧ ∀ t ∈ r.comparison, t = ['t','A','s']) ↔ _
      cases r <;> simp [Root.comparison]
    have no : ¬ThalIt.Obligatory i ∧ ¬ThalIt.Pair i := by
      unfold ThalIt.Obligatory ThalIt.Pair
      dsimp only [i,question]
      cases r <;> decide
    simp only [ThalIt.PlainOK,no.1,no.2,ThalIt.Shared,cmp,not_false_eq_true,
      true_and,false_or]
    exact and_iff_left_of_imp fun e => .inr (by subst r; decide)
  have u : ThalIt.ShortOK i := by
    refine .inr (.inr (.inr ?_))
    rintro ⟨xs,h⟩
    have t := congrArg List.getLast? h
    have k : i.root.toList.getLast? ≠ some 'f' := by
      dsimp only [i,question]
      cases r <;> decide
    exact k (by simpa using t)
  change ThalIt.grant i s.text = true ↔ _
  rw [ThalIt.grant_iff,ThalIt.Suffix,p]
  cases s <;> simp [Ending.text,ThalIt.bare,ThalIt.short,u,Offered]

theorem endings_iff (r : Root) (s : Ending) : s ∈ endings r ↔ Offered r s := by
  rw [endings,List.mem_filter,grant_iff]
  exact and_iff_right (by cases s <;> decide)

/-! Resolve contraction before committing the output. Probing the denial
on the full candidate prevents the ordinary positive grant from winning
merely because the contracted candidate cannot itself show retention. -/

def site (r : Root) (s : Ending) (d : Edit) : StemEndings.Perfect :=
  {entry := String.mk r.body, initial := r.onset, copy := first r,
   left := [r.onset], nucleus := r.middle, right := [r.coda],
   markers := ['l'], thal := true, itAug := s.text.head? == some 'i',
   out := base r d}

open StemEndings in
theorem simple_iff (r : Root) (s : Ending) (d : Edit) :
    SimpleA (site r s d) ↔ r ≠ .raj := by
  have left : r.onset ∈ cons := by cases r <;> decide
  have right : r.coda ∈ cons := by cases r <;> decide
  have mid : r.middle = 'a' ↔ r ≠ .raj := by cases r <;> decide
  exact ⟨fun h => mid.mp h.2.2.1,fun h =>
    ⟨⟨_,left,rfl⟩,⟨_,right,rfl⟩,mid.mpr h,by simp [site,first_eq]⟩⟩

open StemEndings in
theorem environment (r : Root) (s : Ending) (d : Edit) :
    BothEnvs (site r s d) ↔ s = .augmented := by
  unfold BothEnvs WeakLi SetThal
  cases s <;> simp [site,Ending.text,ThalIt.bare,ThalIt.short]

open StemEndings in
theorem ordinary_iff (r : Root) (s : Ending) :
    augE (site r s .contract) = true ↔ s = .augmented ∧ r ≠ .raj := by
  have f : SetThal (site r s .contract) ↔ s = .augmented := by
    cases s <;> simp [SetThal,site,Ending.text,ThalIt.bare,ThalIt.short]
  rw [exactAugmented.iff_spec,f,simple_iff,and_iff_left (show E (site r s .contract) from rfl)]

open StemEndings in
theorem inhibition_iff (r : Root) (s : Ending) :
    inhibition (site r s .keep) = true ↔ s = .augmented ∧ r = .vam := by
  have origin :
      ((site r s .keep).entry = "Sas" ∨ (site r s .keep).entry = "dad" ∨
       (site r s .keep).entry.toList.head? = some 'v' ∨ (site r s .keep).fromGuna) ↔
       r = .vam := by
    simp only [site]
    cases r <;> decide
  have full : Full (site r s .keep) := rfl
  rw [exactInhibition.iff_spec,environment,simple_iff,origin,and_iff_left full]
  exact and_congr_right fun _ => and_iff_right_of_imp (by rintro rfl; decide)

open StemEndings in
theorem optional_iff (r : Root) (s : Ending) (d : Edit) :
    special B157.phanGroup true true (site r s d) = true ↔
      s = .augmented ∧ r = .raj := by
  have out : E (site r s d) ∨ Full (site r s d) := by
    cases d
    · exact .inr rfl
    · exact .inl rfl
  rw [exactSeven.iff_spec,environment,and_iff_left out]
  apply and_congr_right
  intro _
  simp only [site]
  cases r <;> decide

def edits (r : Root) (s : Ending) : List Edit :=
  if StemEndings.inhibition (site r s .keep) then [.keep]
  else if StemEndings.special B157.phanGroup true true (site r s .contract) then
    [.contract,.keep].filter fun d => StemEndings.special B157.phanGroup true true (site r s d)
  else if StemEndings.augE (site r s .contract) then [.contract]
  else [.keep]

def Permitted (r : Root) (s : Ending) : Edit → Prop
  | .contract => s = .augmented ∧ r ≠ .vam
  | .keep => s = .plain ∨ r = .raj ∨ r = .vam

theorem edits_iff (r : Root) (s : Ending) (d : Edit) :
    d ∈ edits r s ↔ Permitted r s d := by
  simp only [edits,inhibition_iff,optional_iff,ordinary_iff,List.mem_filter]
  cases r <;> cases s <;> cases d <;> simp [Permitted,optional_iff]

abbrev Path := Ending × Edit

def boundary (r : Root) (s : Ending) (d : Edit) : ThalIt.Boundary :=
  ⟨stem r d,s.text⟩

def rows (r : Root) :=
  (endings r).flatMap fun s => (edits r s).map fun d => ((s,d),boundary r s d)

def select (x : Event) := if starts x then rows x.root else []

def Route (x : Event) (t : Path) (m : ThalIt.Boundary) :=
  Domain x ∧ Offered x.root t.1 ∧ Permitted x.root t.1 t.2 ∧
  m = boundary x.root t.1 t.2

-- connects: Panini.Whole.ThalIt | Panini.Certified.StemEndings | select_iff | The comparison at tās feeds the seṭ test, then the optional ā extension and v-initial denial resolve the two candidate stems.
theorem select_iff (x : Event) (t : Path) (m : ThalIt.Boundary) :
    (t,m) ∈ select x ↔ Route x t m := by
  rcases t with ⟨s,d⟩
  unfold select
  split
  · rename_i h
    simp only [rows,List.mem_flatMap,endings_iff,List.mem_map,edits_iff,Prod.mk.injEq,
      Route,(starts_iff x).mp h,true_and]
    constructor
    · rintro ⟨_,a,_,b,⟨rfl,rfl⟩,rfl⟩
      exact ⟨a,b,rfl⟩
    · rintro ⟨a,b,rfl⟩
      exact ⟨_,a,_,b,⟨rfl,rfl⟩,rfl⟩
  · rename_i h
    simp [Route,← starts_iff,h]

theorem available (r : Root) (s : Ending) : ∃ d, Permitted r s d := by
  by_cases k : s = .plain
  · exact ⟨.keep,.inl k⟩
  by_cases v : r = .vam
  · exact ⟨.keep,.inr (.inr v)⟩
  exact ⟨.contract,by cases s <;> simp_all [Permitted]⟩

def formation : Pass Event Path ThalIt.Boundary where
  accepts := Domain
  allows := Route
  run := select
  checked := select_iff
  progress x := by
    constructor
    · intro h
      obtain ⟨d,a⟩ := available x.root .augmented
      exact ⟨(.augmented,d),_,h,.inl rfl,a,rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

theorem feeds : formation.Feeds ThalIt.accent := by
  rintro x ⟨s,d⟩ m ⟨_,_,_,rfl⟩
  change s.text = ThalIt.bare ∨ s.text = ThalIt.short
  cases s <;> simp [Ending.text]

def grammar := formation.chain ThalIt.accent feeds

/-- A bare ending has only the preceding vowel. On these seṭ words
every vowel can carry the independent peak. This description counts
distinct positions, without counting two coincident positions twice. -/
def Initials : Edit → Nat
  | .keep => 1
  | .contract => 0

def Tune (s : Ending) (d : Edit) (p : Pattern) :=
  match s with
  | .plain => p = acute (Initials d) 1
  | .augmented => ∃ i j, i + j = Initials d + 2 ∧ p = acute i j

theorem placements (d : Edit) (p : Pattern) :
    ThalIt.SetPitch (Initials d) p ↔ ∃ i j, i + j = Initials d + 2 ∧ p = acute i j := by
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_,_,by omega,rfl⟩
  · rintro ⟨i,j,k,rfl⟩
    cases d
    · change i + j = 3 at k
      have t : (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨
          (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 0) := by omega
      rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        unfold ThalIt.SetPitch <;> decide
    · change i + j = 2 at k
      have t : (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) := by omega
      rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        unfold ThalIt.SetPitch <;> decide

-- connects: Panini.Whole.CopyStem | Panini.Whole.ThalIt | accent_iff | Shortening and loss fix the number of different positions for the independent peak.
theorem accent_iff (r : Root) (s : Ending) (d : Edit) (p : Pattern) :
    p ∈ ThalIt.patterns (boundary r s d) ↔ Tune s d p := by
  have width : ThalIt.before (boundary r s d) = Initials d := by
    change nuclei (String.mk (base r d)) - 1 = _
    cases d <;> simp only [base,first_eq] <;> cases r <;> decide
  rw [ThalIt.patterns_iff,ThalIt.Pitch,width,placements]
  cases s <;> simp [boundary,Ending.text,ThalIt.bare,ThalIt.short,Tune]

def Spelling (r : Root) : Edit → String
  | .keep => String.mk ([r.onset,'a'] ++ r.body)
  | .contract => String.mk [r.onset,'e',r.coda]

theorem spelling_eq (r : Root) (d : Edit) : (stem r d).val = Spelling r d := by
  cases d <;> simp [stem,Spelling,base,first_eq]

def Reading (x : Event) (w : ThalIt.Word) :=
  Domain x ∧ ∃ s d, Offered x.root s ∧ Permitted x.root s d ∧
    w.stem = Spelling x.root d ∧ w.ending = s.text ∧ Tune s d w.tones

-- connects: Panini.Certified.StemEndings | Panini.Whole.ThalIt | output_iff | Project away the history and recover all and only the accented readings from event, root and suffix conditions.
theorem output_iff (x : Event) (w : ThalIt.Word) :
    w ∈ grammar.outputs x ↔ Reading x w := by
  rw [grammar,Pass.outputs_chain,List.mem_flatMap]
  change (∃ m ∈ (select x).map Prod.snd,
      w ∈ ((ThalIt.patterns m).map fun p => (p,ThalIt.spell m p)).map Prod.snd) ↔ _
  simp only [List.map_map,Function.comp_def,List.mem_map,Prod.exists,select_iff,Route]
  constructor
  · rintro ⟨_,⟨s,d,_,⟨h,a,b,rfl⟩,rfl⟩,p,k,rfl⟩
    exact ⟨h,s,d,a,b,spelling_eq _ _,rfl,(accent_iff _ _ _ _).mp k⟩
  · rcases w with ⟨u,v,p⟩
    rintro ⟨h,s,d,a,b,hu,hv,k⟩
    change u = _ at hu
    change v = _ at hv
    rw [← spelling_eq] at hu
    subst u v
    exact ⟨_,⟨s,d,_,⟨h,a,b,rfl⟩,rfl⟩,p,(accent_iff _ _ _ _).mpr k,rfl⟩

/-- Once iṭ is audible, three tone positions characterize exactly
the stems with e. Without this hypothesis śaśaktha would refute it. -/
theorem recover (x : Event) (w : ThalIt.Word) (h : w ∈ grammar.outputs x)
    (aug : w.ending = ThalIt.short) :
    w.tones.length = 3 ↔ w.stem.toList[1]? = some 'e' := by
  obtain ⟨_,s,d,_,_,u,v,k⟩ := (output_iff x w).mp h
  have hs : s = .augmented := by
    rw [v] at aug
    cases s <;> simp [Ending.text,ThalIt.bare,ThalIt.short] at aug ⊢
  subst s
  obtain ⟨i,j,total,p⟩ := k
  have size : w.tones.length = Initials d + 3 := by
    rw [p,(B132.one_peak i j).1]
    omega
  rw [size,u]
  cases d <;> cases x.root <;> decide

theorem continues (x : Event) (s : Ending) (d : Edit)
    (h : Domain x) (a : Offered x.root s) (b : Permitted x.root s d) :
    ∃ p w, (((s,d),boundary x.root s d,p),w) ∈ grammar.run x :=
  formation.continues ThalIt.accent feeds ((select_iff _ _ _).mpr ⟨h,a,b,rfl⟩)

theorem progress (x : Event) : Domain x ↔ ∃ w, w ∈ grammar.outputs x := by
  constructor
  · intro h
    obtain ⟨d,b⟩ := available x.root .augmented
    obtain ⟨p,w,k⟩ := continues x .augmented d h (.inl rfl) b
    exact ⟨w,List.mem_map.mpr ⟨_,k,rfl⟩⟩
  · rintro ⟨w,k⟩
    exact ((output_iff x w).mp k).1

/-- The choice tree has one reduced copy, two possible exponents, at
most two edits per exponent and four pitch sites. Only rāj can branch
on edit and it has no bare ending. All traversals are over finite lists. -/
def count : Root → Nat
  | .nad => 3
  | .raj => 7
  | _ => 4

theorem inventory (x : Event) :
    (grammar.outputs x).length = if starts x then count x.root else 0 := by
  rw [grammar,Pass.outputs_chain]
  change (((select x).map Prod.snd).flatMap ThalIt.accent.outputs).length = _
  unfold select
  split
  · cases x.root <;> decide
  · rfl

theorem bounded (x : Event) : (grammar.outputs x).length ≤ 7 := by
  rw [inventory]
  split
  · cases x.root <;> decide
  · decide

def exampleOf (r : Root) : Event :=
  {root := r, time := {now := 13,dawn := 11,recent := 8,first := ⟨4,some 2⟩},
   token := 4, perceived := [3], actor := ⟨5,1⟩, pronoun := some ⟨.yusmad,5,.understood⟩}

theorem contrast :
    grammar.outputs (exampleOf .sak) =
      [⟨"SaSak",ThalIt.bare,acute 1 1⟩,⟨"Sek",ThalIt.short,acute 0 2⟩,
       ⟨"Sek",ThalIt.short,acute 1 1⟩,⟨"Sek",ThalIt.short,acute 2 0⟩] ∧
    ⟨"ned",ThalIt.short,acute 2 0⟩ ∈ grammar.outputs (exampleOf .nad) ∧
    ⟨"rej",ThalIt.short,acute 0 2⟩ ∈ grammar.outputs (exampleOf .raj) ∧
    ⟨"rarAj",ThalIt.short,acute 1 2⟩ ∈ grammar.outputs (exampleOf .raj) ∧
    ⟨"vavam",ThalIt.short,acute 3 0⟩ ∈ grammar.outputs (exampleOf .vam) := by
  decide

theorem controls :
    grammar.outputs {(exampleOf .sak) with perceived := [4]} = [] ∧
    grammar.outputs {(exampleOf .nad) with actor := ⟨5,2⟩} = [] ∧
    grammar.outputs {(exampleOf .raj) with pronoun := some ⟨.yusmad,6,.spoken⟩} = [] ∧
    ⟨"Sek",ThalIt.bare,acute 0 1⟩ ∉ grammar.outputs (exampleOf .sak) ∧
    ⟨"SaSak",ThalIt.short,acute 1 2⟩ ∉ grammar.outputs (exampleOf .sak) ∧
    ⟨"rarej",ThalIt.short,acute 1 2⟩ ∉ grammar.outputs (exampleOf .raj) ∧
    ⟨"rej",ThalIt.short,acute 3 0⟩ ∉ grammar.outputs (exampleOf .raj) ∧
    ⟨"vem",ThalIt.short,acute 1 1⟩ ∉ grammar.outputs (exampleOf .vam) := by
  decide

end Panini.Whole.PerfectLoss
