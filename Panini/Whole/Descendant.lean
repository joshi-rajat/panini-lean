import Panini.Certified.FeminineDerivations
import Panini.Whole.Pass

/-!
# Descendant selection and the fate of the new layer, 4.1.92–103

We take the derivational branch of 4.1.82. The input is the analyzed
genitive construction of FamilyNames, with the intended rank *before*
the feminine correction. The initial lexeme of a previously derived
gotra, the simple current citation, clan readings, bāhvādi lexicon and
usage are supplied. The history is outermost first. The contemplated
next formation supplies its sense number and onset after substitution.
No pending external luk, supplementary vārttikas or compounds here.

This is competition within a fragment. Rank-specific grants take precedence
over general descent, with both choices preserved for 4.1.103. Co-grants
in one tier survive as alternatives in this fragment, including overlap of
the kuñja and naḍa lists. We include the bidādi sage fallback *only* for
the two names whose competition with 4.1.102 the commentary describes.
Other grants beyond 103 are out of scope. Interpret the residual aṇ and
iñ results subject to this exclusion. In particular the unpaired Śalaṅku
reading needs an independent iñ ground to obtain Śālaṅki. Outputs retain
the historical base at attachment after local edits. Only the layer list
is adjusted for luk. We stop before vṛddhi, it deletion, ordinary phonology,
feminine suffixes, inflection or assignment of the next suffix.

Sources: Kāśikāvṛtti ad 4.1.90–103, especially 91 on optional loss,
93–94 on the primary source and the feminine, 98–99 on the lists,
100–101 on gotra origin, 102 on the two different fallbacks and
103 on the old lineage reading of Droṇa.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
For the open bāhvādi class and edits we follow the reading of exactBahu.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.96.htm
-/

namespace Panini.Whole.Descendant
open Certified.FamilyNames
open Certified.FeminineDerivations.Descent
open Batch.B068 (Affix)

structure Request where
  family : Family
  initial : String := ""
  special : SpecialClan := .other
  lexicon : List LexicalClass := []
  usage : Usage := .other
  meaningRule : Nat := 0
  onset : Option Sound := none

/-- Route from the actual source. Young feminine resets the intended
rank and requires the primary source, just as a gotra request does. -/
def authorized (f : Family) : Bool :=
  interpret ⟨f.toFrame,.authorize f.source f.stem⟩ &&
    match f.grade with
    | .gotra => route .gotra ⟨f,[.gotra]⟩
    | .young => route .young ⟨f,if f.feminine then [.gotra] else [.gotra,.young]⟩
    | _ => true

theorem authorized_iff (f : Family) : authorized f = true ↔ Eligible f := by
  cases h : f.grade <;> cases k : f.feminine <;>
    simp [authorized,exactDescent.iff_spec,meaning,exactOne.iff_spec,oneGotra,
      exactYounger.iff_spec,younger,Eligible,h,k,and_assoc]

abbrev Form := String × Affix

def ask (x : Request) (a : Form) : Ask :=
  ⟨x.family,atBase x.family a.1 a.2⟩

def entry (x : Request) (a : Form) : OpenEntry :=
  ⟨⟨ask x a,none⟩,x.lexicon,x.usage⟩

/-- These are propositions about unrestricted proposed bases and marks.
No enumeration or priority order is built into the local evidence. -/
def Ranked (x : Request) (a : Form) : Prop :=
  kunjaReading (ask x a) ∨ nadaSpec ⟨ask x a,x.special⟩ ∨
  subsequentSpec ⟨ask x a,x.initial⟩ ∨ laterReading (ask x a) ∨
  phakReading (ask x a) ∨ dronaReading (ask x a)

def Named (x : Request) (a : Form) : Prop :=
  bahuSpec (entry x a) ∨ sudhatrReading (ask x a) ∨
  (x.family.stem ∈ ["śaradvat","śunaka"] ∧ firstSpec ⟨ask x a,true⟩)

def ranked (x : Request) (a : Form) : Bool :=
  let q := ask x a
  kunja q || nada ⟨q,x.special⟩ || subsequent ⟨q,x.initial⟩ ||
    laterPhak q || matchedPhak q || optionalPhak q

def named (x : Request) (a : Form) : Bool :=
  bahu (entry x a) || sudhatr (ask x a) ||
    (["śaradvat","śunaka"].contains x.family.stem && first ⟨ask x a,true⟩)

theorem ranked_iff (x : Request) (a : Form) : ranked x a = true ↔ Ranked x a := by
  simp only [ranked,Ranked,Bool.or_eq_true,or_assoc,exactKunja.iff_spec,
    exactNada.iff_spec,exactHarita.iff_spec,exactLaterPhak.iff_spec,
    exactThreeClans.iff_spec,exactOptionalPhak.iff_spec]

theorem named_iff (x : Request) (a : Form) : named x a = true ↔ Named x a := by
  simp only [named,Named,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,
    or_assoc,exactBahu.iff_spec,exactSudhatr.iff_spec,exactBida.iff_spec]

/-- Insert the unedited base once even if it coincides with a replacement. -/
def rankPool (s : String) : List Form :=
  [(s,.«iñ»),(s,.«cphañ»),("śalaṅka",.phak),("kroṣṭa",.phak),("amuṣya",.phak)].insert
    (s,.phak)

def namePool (s : String) : List Form :=
  ([(s,.«añ»),("sudhātak",.«iñ»)].insert (String.mk s.toList.dropLast,.«iñ»)).insert
    (s,.«iñ»)

private theorem offered (x : Request) (a : Form) (s : String) (m : Affix) :
    Offer (ask x a) (.attach x.family.source s (.known m)) ↔ a = (s,m) := by
  cases a
  simp [Offer,ask,atBase]

private theorem options (x : Request) (a : Form) (m n : Affix) :
    Options (ask x a) m n ↔ a = (x.family.stem,m) ∨ a = (x.family.stem,n) := by
  cases a
  simp [Options,ask,atBase,attach]

private theorem source (x : Request) (a : Form) : (ask x a).input = x.family := rfl

theorem rankPool_complete (x : Request) (a : Form) (h : Ranked x a) :
    a ∈ rankPool x.family.stem := by
  simp only [Ranked,kunjaReading,nadaSpec,subsequentSpec,laterReading,phakReading,
    dronaReading,attach,atBase,source,offered,options] at h
  rcases h with ⟨_,_,_,rfl⟩ | ⟨_,_,h⟩ | ⟨_,_,_,_,_,rfl⟩ |
    ⟨_,_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ | ⟨_,_,_,h⟩
  · simp [rankPool]
  · rcases h with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [rankPool]
  · simp [rankPool]
  · simp [rankPool]
  · simp [rankPool]
  · rcases h with rfl | rfl <;> simp [rankPool]

theorem namePool_complete (x : Request) (a : Form) (h : Named x a) :
    a ∈ namePool x.family.stem := by
  simp only [Named,bahuSpec,entry,sudhatrReading,firstSpec,
    attach,atBase,source,offered] at h
  rcases h with ⟨_,_,_,_,h⟩ | ⟨_,_,rfl⟩ | ⟨hs,_,_,_,h⟩
  · split at h <;> subst a <;> simp [namePool]
  · simp [namePool]
  · rcases h with ⟨he,_⟩ | ⟨_,rfl⟩
    · simp [he] at hs
    · simp [namePool]

def Regular (s : String) (a : Form) :=
  let short := ∃ xs, s.toList = xs ++ ['a']
  (short ∧ a = (s,.«iñ»)) ∨ (¬short ∧ a = (s,.«aṇ»))

def regular (x : Request) : Form :=
  let s := x.family.stem
  if shortA (ask x (s,.«iñ»)) then (s,.«iñ») else (s,.«aṇ»)

theorem regular_iff (x : Request) (h : Eligible x.family) (a : Form) :
    a = regular x ↔ Regular x.family.stem a := by
  have test : shortA (ask x (x.family.stem,.«iñ»)) = true ↔
      ∃ xs, x.family.stem.toList = xs ++ ['a'] := by
    simp only [exactShortA.iff_spec,shortReading,source,attach,offered,h,and_true,true_and]
  unfold regular Regular
  simp only [test]
  split <;> simp_all

/-- Specific grounds displace a whole lower tier for this occurrence.
The ordinary iñ of Droṇa survives via 103 itself. -/
def Wins (x : Request) (a : Form) :=
  Ranked x a ∨ (¬∃ b, Ranked x b) ∧
    (Named x a ∨ (¬∃ b, Named x b) ∧ Regular x.family.stem a)

def prefer (xs ys : List Form) := if xs.isEmpty then ys else xs

theorem prefer_iff (xs ys : List Form) (a : Form) :
    a ∈ prefer xs ys ↔ a ∈ xs ∨ (¬∃ b, b ∈ xs) ∧ a ∈ ys := by
  cases xs <;> simp [prefer]

def select (x : Request) : List Form :=
  if authorized x.family then
    prefer ((rankPool x.family.stem).filter (ranked x))
      (prefer ((namePool x.family.stem).filter (named x)) [regular x])
  else []

theorem selected (x : Request) (a : Form) :
    a ∈ select x ↔ Eligible x.family ∧ Wins x a := by
  have h₁ (b : Form) :
      b ∈ (rankPool x.family.stem).filter (ranked x) ↔ Ranked x b := by
    rw [List.mem_filter,ranked_iff,and_iff_right_of_imp (rankPool_complete x b)]
  have h₂ (b : Form) :
      b ∈ (namePool x.family.stem).filter (named x) ↔ Named x b := by
    rw [List.mem_filter,named_iff,and_iff_right_of_imp (namePool_complete x b)]
  unfold select
  split <;> rename_i h <;> rw [authorized_iff] at h
  · simp only [h,true_and,prefer_iff,h₁,h₂,List.mem_singleton,regular_iff x h,Wins]
  · simp [h]

theorem progress (x : Request) (h : Eligible x.family) : ∃ a, Wins x a := by
  by_cases hr : ∃ a, Ranked x a
  · obtain ⟨a,k⟩ := hr
    exact ⟨a,.inl k⟩
  by_cases hn : ∃ a, Named x a
  · obtain ⟨a,k⟩ := hn
    exact ⟨a,.inr ⟨hr,.inl k⟩⟩
  exact ⟨regular x,.inr ⟨hr,.inr ⟨hn,(regular_iff x h _).mp rfl⟩⟩⟩


/-! The second pass receives the newly *selected* marked affix and its
purpose. Neither can be supplied independently to the composite run. -/

structure Stage where
  source : Nat
  base : String
  next : Next

def put (x : Request) (a : Form) : Stage :=
  ⟨x.family.source,a.1,⟨x.meaningRule,x.onset,x.family.history,
    ⟨target x.family,.known a.2⟩,false⟩⟩

def selection : Pass Request Form Stage where
  accepts x := Eligible x.family
  allows x a m := Eligible x.family ∧ Wins x a ∧ m = put x a
  run x := (select x).map fun a => (a,put x a)
  checked := by
    intro x a m
    rw [List.mem_map]
    constructor
    · rintro ⟨b,k,e⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨((selected x b).mp k).1,((selected x b).mp k).2,rfl⟩
    · rintro ⟨h,k,rfl⟩
      exact ⟨a,(selected x a).mpr ⟨h,k⟩,rfl⟩
  progress x := by
    constructor
    · intro h
      obtain ⟨a,k⟩ := progress x h
      exact ⟨a,put x a,h,k,rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

structure Word where
  source : Nat
  base : String
  layers : List Layer
  deriving DecidableEq

def Due (m : Stage) := Ahead m.next ∧ m.next.last.grade = .young

def Optional (m : Stage) :=
  m.next.last.mark = .known .phak ∨ m.next.last.mark = .known .«phiñ»

/-- The action bit records luk. The new affix alone is elidable. -/
def Permitted (m : Stage) (luk : Bool) :=
  if luk then Due m else ¬Due m ∨ Optional m

def word (m : Stage) (luk : Bool) : Word :=
  ⟨m.source,m.base,if luk then m.next.earlier else m.next.last :: m.next.earlier⟩

def realize (m : Stage) : List (Bool × Word) :=
  if youngLoss false ⟨m.next,m.next.earlier⟩ then
    if youngLoss true ⟨m.next,retained m.next⟩ then
      [(true,word m true),(false,word m false)]
    else [(true,word m true)]
  else [(false,word m false)]

theorem realized (m : Stage) (luk : Bool) (w : Word) :
    (luk,w) ∈ realize m ↔ Permitted m luk ∧ w = word m luk := by
  have del : youngLoss false ⟨m.next,m.next.earlier⟩ = true ↔ Due m := by
    simp [exactYoungLoss.iff_spec,youthReading,Due]
  have alt : youngLoss true ⟨m.next,retained m.next⟩ = true ↔ Due m ∧ Optional m := by
    simp [exactOptionalLoss.iff_spec,optionalReading,retained,Due,Optional,and_assoc]
  by_cases h : Due m
  · by_cases k : Optional m
    · have a := alt.mpr ⟨h,k⟩
      cases luk <;> simp [realize,del.mpr h,a,Permitted,h,k]
    · have a := Bool.eq_false_iff.mpr fun t => k (alt.mp t).2
      cases luk <;> simp [realize,del.mpr h,a,Permitted,h,k]
  · have a := Bool.eq_false_iff.mpr fun t => h (del.mp t)
    cases luk <;> simp [realize,a,Permitted,h]

def loss : Pass Stage Bool Word where
  accepts _ := True
  allows m b w := Permitted m b ∧ w = word m b
  run := realize
  checked := realized
  progress m := by
    refine iff_of_true trivial ?_
    by_cases h : Due m
    · exact ⟨true,word m true,h,rfl⟩
    · exact ⟨false,word m false,Or.inl h,rfl⟩

/-- Total finite search. At most six rank forms and four name forms
are tested, with one residual choice. Each winner feeds exactly one
loss decision with at most two realizations. -/
def grammar := selection.chain loss (fun _ _ _ _ => True.intro)

-- connects: Panini.Certified.FamilyNames | Panini.Certified.FeminineDerivations | derivation | Recover all and only winning proposals on the analyzed source and the permitted fate of the actual new layer.
theorem derivation (x : Request) (a : Form) (m : Stage) (luk : Bool) (w : Word) :
    ((a,m,luk),w) ∈ grammar.run x ↔
      Eligible x.family ∧ Wins x a ∧ m = put x a ∧ Permitted m luk ∧ w = word m luk := by
  rw [grammar.checked]
  change (Eligible x.family ∧ Wins x a ∧ m = put x a) ∧
    (Permitted m luk ∧ w = word m luk) ↔ _
  simp only [and_assoc]

theorem productive (x : Request) : grammar.run x ≠ [] ↔ Eligible x.family :=
  (grammar.productive x).symm

theorem survives {x : Request} {a : Form} (h : a ∈ select x) :
    ∃ luk w, ((a,put x a,luk),w) ∈ grammar.run x := by
  exact selection.continues loss (fun _ _ _ _ => True.intro)
    ((selection.checked _ _ _).mpr ⟨((selected x a).mp h).1,((selected x a).mp h).2,rfl⟩)

/-! A consequence with no references to ranking in its criterion:
which constructions have *both* realizations of the very same award? -/

def Young (x : Request) :=
  x.family.grade = .young ∧ x.family.feminine = false

def Patronymic (x : Request) :=
  (x.initial ∈ harita ∧ x.family.history = [⟨.gotra,.known .«añ»⟩]) ∨
    x.family.history = [⟨.gotra,.known .«yañ»⟩] ∨
    x.family.history = [⟨.gotra,.known .«iñ»⟩]

def VowelAhead (x : Request) :=
  41083 < x.meaningRule ∧ x.meaningRule < 44002 ∧
    ∃ onset, x.onset = some onset ∧ onset ∈ [Sound.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au]

theorem young_ranked (x : Request) (a : Form) (h : Young x) :
    Ranked x a ↔ Descent x.family.toFrame ∧ Patronymic x ∧ a = (x.family.stem,.phak) := by
  simp [Ranked,kunjaReading,nadaSpec,subsequentSpec,laterReading,phakReading,dronaReading,
    source,Gotra,h.1,h.2,attach,offered,Patronymic,and_assoc,← and_or_left,← or_and_right]
  intro _
  simp only [or_and_right,and_assoc]

theorem optional_ranked {x : Request} {a : Form}
    (h : Wins x a) (o : Optional (put x a)) : Ranked x a := by
  rcases h with h | ⟨_,h | ⟨_,h⟩⟩
  · exact h
  · have n := namePool_complete x a h
    simp [Optional,put] at o
    obtain ⟨s,m⟩ := a
    change m = .phak ∨ m = .«phiñ» at o
    rcases o with rfl | rfl <;> simp [namePool] at n
  · rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [Optional,put] at o

theorem due_iff (x : Request) (a : Form) :
    Due (put x a) ↔ VowelAhead x ∧ Young x := by
  change VowelAhead x ∧ target x.family = .young ↔ _
  cases g : x.family.grade <;> cases f : x.family.feminine <;>
    simp [target,g,f,Young]

def Both (x : Request) (a : Form) :=
  ((a,put x a,true),word (put x a) true) ∈ grammar.run x ∧
  ((a,put x a,false),word (put x a) false) ∈ grammar.run x

-- connects: Panini.Certified.FamilyNames | Panini.Certified.FeminineDerivations | both_iff | Characterize dual realization by the genitive link, rank, originating gotra suffix, haritādi restriction and prospective contact.
theorem both_iff (x : Request) (a : Form) :
    Both x a ↔ Descent x.family.toFrame ∧ Young x ∧ Patronymic x ∧
      VowelAhead x ∧ a = (x.family.stem,.phak) := by
  simp only [Both,derivation,Permitted,if_true,Bool.false_eq_true,if_false,
    and_true,true_and]
  constructor
  · rintro ⟨⟨e,w,d⟩,_,_,k⟩
    have o := k.resolve_left (not_not_intro d)
    obtain ⟨v,y⟩ := (due_iff x a).mp d
    obtain ⟨_,p,b⟩ := (young_ranked x a y).mp (optional_ranked w o)
    exact ⟨e.1,y,p,v,b⟩
  · rintro ⟨d,y,p,v,rfl⟩
    have e : Eligible x.family := by
      refine ⟨d,.inr (.inr (.inr (.inr ⟨y.1,y.2,?_⟩)))⟩
      rcases p with ⟨_,t⟩ | t | t
      · exact ⟨.known .«añ»,t⟩
      · exact ⟨.known .«yañ»,t⟩
      · exact ⟨.known .«iñ»,t⟩
    have w : Wins x (x.family.stem,.phak) :=
      .inl ((young_ranked x _ y).mpr ⟨d,p,rfl⟩)
    exact ⟨⟨e,w,(due_iff x _).mpr ⟨v,y⟩⟩,e,w,.inr (.inl rfl)⟩

/-! ## Reuse the selected gotra as the next source

The analyst supplies the *new* case analysis and citation after the
intervening phonology, separately for each output. The history and
initial stem are wired through, overriding any values in that input.
This continuation requests a nonfeminine young descendant. -/

abbrev Run := (Form × Stage × Bool) × Word

def record (x : Request) (a : Form) (luk : Bool) : Run :=
  ((a,put x a,luk),word (put x a) luk)

def renew (x : Request) (read : Word → Request) (w : Word) : Request :=
  let y := read w
  { y with
    initial := x.family.stem
    family := {y.family with grade := .young, feminine := false, history := w.layers} }

/-- Two finite runs with every path retained. -/
def generations (x : Request) (read : Word → Request) : List (Run × Run) :=
  (grammar.run x).flatMap fun r =>
    (grammar.run (renew x read r.2)).map fun t => (r,t)

theorem generations_iff (x : Request) (read : Word → Request) (r t : Run) :
    (r,t) ∈ generations x read ↔
      r ∈ grammar.run x ∧ t ∈ grammar.run (renew x read r.2) := by
  simp only [generations,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,h,_,k,rfl,rfl⟩
    exact ⟨h,k⟩
  · rintro ⟨h,k⟩
    exact ⟨r,h,t,k,rfl,rfl⟩

def DualContinuation (x : Request) (read : Word → Request) (a b : Form) :=
  let r := record x a false
  let y := renew x read r.2
  (r,record y b true) ∈ generations x read ∧
  (r,record y b false) ∈ generations x read

private theorem dual_iff (x : Request) (read : Word → Request) (a b : Form) :
    DualContinuation x read a b ↔ record x a false ∈ grammar.run x ∧
      Both (renew x read (record x a false).2) b := by
  simp only [DualContinuation,generations_iff]
  constructor
  · exact fun h => ⟨h.1.1,h.1.2,h.2.2⟩
  · exact fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩

/-- The only añ made here is the Śaradvat or Śunaka fallback. Neither
is haritādi. Yañ can be read from a supplied history but is never
created by this portion of the grammar. -/
private theorem transmissible (x : Request) (a : Form) (h : Wins x a) :
    (x.family.stem ∈ harita ∧ a.2 = .«añ» ∨ a.2 = .«yañ» ∨ a.2 = .«iñ») ↔
      a.2 = .«iñ» := by
  refine ⟨fun k => ?_,fun e => .inr (.inr e)⟩
  rcases h with h | ⟨_,h | ⟨_,h⟩⟩
  · have hp := rankPool_complete x a h
    simp only [rankPool,List.mem_insert_iff,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  · simp only [Named,bahuSpec,entry,sudhatrReading,firstSpec,
      attach,atBase,source,offered] at h
    rcases h with ⟨_,_,_,_,e⟩ | ⟨_,_,rfl⟩ | ⟨hs,_,_,_,e⟩
    · split at e <;> subst a <;> rfl
    · rfl
    · rcases e with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp at k hs
      all_goals
        rcases hs with t | t <;> rw [t] at k
        · exact ((by decide : "śaradvat" ∉ harita) k).elim
        · exact ((by decide : "śunaka" ∉ harita) k).elim
  · rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · rfl
    · simp at k

-- connects: Panini.Certified.FamilyNames | Panini.Certified.FeminineDerivations | transmitted_iff | Exactly the effective gotra iñ branches of this fragment support both realizations of a subsequent young phak at a new valid genitive and vowel contact.
theorem transmitted_iff (x : Request) (read : Word → Request) (a b : Form)
    (g : x.family.grade = .gotra) :
    DualContinuation x read a b ↔
      let y := read (record x a false).2
      Eligible x.family ∧ Wins x a ∧ a.2 = .«iñ» ∧
        Descent y.family.toFrame ∧ VowelAhead y ∧ b = (y.family.stem,.phak) := by
  rw [dual_iff,both_iff]
  have firstRun : record x a false ∈ grammar.run x ↔ Eligible x.family ∧ Wins x a := by
    simp [record,derivation,Permitted,due_iff,Young,g]
  rw [firstRun]
  simp only [and_assoc]
  refine and_congr_right fun e => and_congr_right fun win => ?_
  have hist : x.family.history = [] := by
    simpa [Eligible,g] using e.2
  have layers : (record x a false).2.layers = [⟨.gotra,.known a.2⟩] := by
    simp [record,word,put,target,g,hist]
  have parent : Patronymic (renew x read (record x a false).2) ↔ a.2 = .«iñ» := by
    simp [Patronymic,renew,layers,transmissible x a win]
  rw [parent]
  simp [renew,Young,VowelAhead,and_left_comm]

/-! ## Controls at the public output boundary -/

private def fromName (key : String) (rank : Grade := .gotra)
    (clan : Clan := .other) : Request :=
  { family := {stem := key, grade := rank, clan := clan}
    meaningRule := 43120
    onset := some .i }

private def single (s : String) (m : Affix) (g : Grade := .gotra) : Word :=
  ⟨1,s,[⟨g,.known m⟩]⟩

theorem priorities :
    grammar.outputs (fromName "śunaka" .gotra .vatsa) = [single "śunaka" .phak] ∧
    grammar.outputs (fromName "śunaka" .gotra .bhrgu) = [single "śunaka" .«añ»] ∧
    grammar.outputs (fromName "darbha" .gotra .agrayana) = [single "darbha" .phak] ∧
    grammar.outputs (fromName "darbha" .gotra .vatsa) = [single "darbha" .«iñ»] ∧
    grammar.outputs (fromName "kuñja") = [single "kuñja" .«cphañ»] ∧
    grammar.outputs (fromName "kuñja" .immediate) = [single "kuñja" .«iñ» .immediate] := by
  decide

theorem local_edits :
    grammar.outputs (fromName "sudhātṛ") = [single "sudhātak" .«iñ»] ∧
    grammar.outputs (fromName "śalaṅku" .gotra .kausika) = [single "śalaṅka" .phak] ∧
    grammar.outputs {fromName "amitaujas" with
      lexicon := [.bahvadi], usage := .lineageFounder} = [single "amitauja" .«iñ»] ∧
    grammar.outputs {fromName "bāhu" with
      lexicon := [.bahvadi], usage := .unrelatedNamesake} = [single "bāhu" .«aṇ»] := by
  decide

theorem origin_controls :
    grammar.outputs {fromName "droṇa" with family.governor := 7} = [] ∧
    grammar.outputs {fromName "droṇa" with family.analysis := [2,1]} = [] ∧
    grammar.outputs {fromName "droṇa" with family.sense := .possession} = [] ∧
    grammar.outputs {fromName "droṇa" with family.history := [⟨.gotra,.known .«iñ»⟩]} = [] ∧
    grammar.outputs {fromName "dākṣi" .young with
      family.history := [⟨.immediate,.known .«iñ»⟩]} = [] ∧
    grammar.outputs {fromName "droṇa" .young with family.feminine := true} =
      [single "droṇa" .phak,single "droṇa" .«iñ»] := by
  decide

private def haritaYoung : Request :=
  { fromName "hārita" .young with
    initial := "harita"
    family.history := [⟨.gotra,.known .«añ»⟩] }

theorem contact_controls :
    grammar.outputs haritaYoung =
      [single "hārita" .«añ»,⟨1,"hārita",[⟨.young,.known .phak⟩,⟨.gotra,.known .«añ»⟩]⟩] ∧
    grammar.outputs {haritaYoung with onset := some .k} =
      [⟨1,"hārita",[⟨.young,.known .phak⟩,⟨.gotra,.known .«añ»⟩]⟩] ∧
    grammar.outputs {haritaYoung with meaningRule := 44002} =
      [⟨1,"hārita",[⟨.young,.known .phak⟩,⟨.gotra,.known .«añ»⟩]⟩] ∧
    select {haritaYoung with initial := "bida",family.stem := "baida"} =
      [("baida",.«iñ»)] ∧
    grammar.outputs {haritaYoung with initial := "bida",family.stem := "baida"} =
      [single "baida" .«añ»] := by
  decide

/-- Supply the two oral citations after the intervening sound changes.
These examples compare marked paths only. -/
private def dronaChild (w : Word) : Request :=
  fromName (if w.layers = [⟨.gotra,.known .«iñ»⟩] then "drauṇi" else "drauṇāyana")

theorem two_generations :
    (generations (fromName "droṇa") dronaChild).map
      (fun p => (p.1.1.1.2,p.2.1.1.2,p.2.1.2.2,p.2.2.layers)) =
      [(.phak,.«iñ»,true,[⟨.gotra,.known .phak⟩]),
       (.«iñ»,.phak,true,[⟨.gotra,.known .«iñ»⟩]),
       (.«iñ»,.phak,false,[⟨.young,.known .phak⟩,⟨.gotra,.known .«iñ»⟩])] := by
  decide

end Panini.Whole.Descendant
