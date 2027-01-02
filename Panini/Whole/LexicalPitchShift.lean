import Panini.Whole.BaseToneSelection
import Panini.Certified.PitchConditions

/-!
# A stem accent, a proposal on the next item and its possible cancellation

At a single analyzed boundary an ordinary suP slot (no śi replacement)
or possessive matup follows a vocalic stem. Restrict the audible following
item to one vowel. First resolve the indicated stem accents, using a
supplied earlier contour only where none of these stem rules applies.
A proposal to move the high then competes with the prohibitions. The
stem reading is kept separately until that decision, so cancellation
can recover it even after the proposed replacement lowered every stem
vowel. This models the independent tones at the end of this fragment.

Readings as in the local notes to AccentRemainders and PitchConditions,
especially the precedence of 170 over 222, the comparison form for
177, the passage restriction for 178 and Nyāsa on the reach of 182.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.182.htm

SLP1 spelling, sense, derivation, source of a substitution, prior tone,
boundary, ordinary case identity and any cited Vedic readings are
analysis data. Use the actual split before matup or vatī in a name and
before the residue of añc for that root. The following item is separate
from both. For 177 supply the shape before possessive matup and the
current plural stem with the same vowel positions (including regular
lengthening). For 182 supply the nominative comparison before n loss.
For numerals we include only the nām environment with nasal onset,
outside the penult alternation. No analysis of arbitrary strings or
general competition between other rules is claimed. A result records
the stem reading, the rule responsible at attachment and the outcome.
Absence of an attachment rule gives no such record.
-/

namespace Panini.Whole.LexicalPitchShift

open Batch Certified AccentBases AccentRemainders PitchConditions
open B132 (Pattern Tone acute lows nuclei)

structure Input where
  left : String
  residue : String := ""
  key : String
  prior : Pattern := []
  gender : Indeclinables.Gender := .masculine
  name : Bool := false
  innerMatup : Bool := false
  secondary : Bool := false
  slot : Option Indeclinables.Slot
  ending : String
  register : Register := .ordinary
  source : AccentRemainders.Source := .lexeme
  history : Derivation := .other
  beforeSu : String
  locative : String := ""
  original : String := ""
  nut : Bool := false
  ngi : Bool := false
  passage : Nat := 0
  citations : List (Nat × String × Pattern) := []

def stem (x : Input) := x.left ++ x.residue
def count (x : Input) := nuclei (stem x)

theorem sum (x : Input) : nuclei x.left + nuclei x.residue = count x := by
  simp [count,stem,nuclei,List.filter_append]

def gender : Indeclinables.Gender → AccentRemainders.Gender
  | .feminine => .feminine | .masculine => .masculine | .neuter => .neuter

def interior (x : Input) : Form :=
  {base := x.left, ending := x.residue, key := x.key, taddhita := x.secondary,
   name := x.name, suffix := if x.innerMatup then .matup else .other}

def stemTest (x : Input) (p : Pattern) :=
  let q : Ask := ⟨interior x,p⟩
  let nf : NameForm := ⟨q,gender x.gender⟩
  sixStems ⟨{base := stem x},p⟩ || beforeMat nf || atVati 'a' nf ||
    atVati 'I' nf || reduced ⟨q,x.residue⟩

def Edge (s : String) (a : Char) := ∃ pre, s.toList = pre ++ [a]

def Six (x : Input) :=
  stem x = "tyAga" ∨ stem x = "rAga" ∨ stem x = "hAsa" ∨
  stem x = "kuha" ∨ stem x = "SvaWa" ∨ stem x = "kraTa"

def Before (x : Input) :=
  (x.gender = .feminine ∧ x.name = true ∧ Edge x.left 'A' ∧ x.innerMatup = true) ∨
  (x.key = "aYc" ∧ x.residue = "c" ∧ x.secondary = false)

def Final (x : Input) :=
  x.gender = .feminine ∧ x.name = true ∧
    (Edge x.left 'a' ∨ Edge x.left 'I') ∧ x.residue = "vatI"

def StemSite (x : Input) (i : Nat) :=
  (Six x ∧ (i = 0 ∨ i = 1)) ∨
  (Before x ∧ nuclei x.left ≠ 0 ∧ i = nuclei x.left - 1) ∨
  (Final x ∧ i = count x - 1)

def high (x : Input) (i : Nat) := acute i (count x - i - 1)

theorem stemTest_iff (x : Input) (i : Nat) (h : i < count x) :
    stemTest x (high x i) = true ↔ StemSite x i := by
  have pk (f : Form) (w : size f = count x) (j : Nat) :
      Peak ⟨f,high x i⟩ j ↔ i = j := by
    change (j < size f ∧ acute i (count x - i - 1) = acute j (size f - j - 1)) ↔ _
    rw [w]
    constructor
    · rintro ⟨_,e⟩
      exact Classical.byContradiction fun ne => B132.different_sites ne e
    · rintro rfl
      exact ⟨h,rfl⟩
  have pg := pk (interior x) (sum x)
  have ps := pk {base := stem x} (Nat.add_zero _)
  have fg : gender x.gender = .feminine ↔ x.gender = .feminine := by
    cases x.gender <;> decide
  have m : (interior x).suffix = .matup ↔ x.innerMatup = true := by
    simp [interior]
  have c : (x.residue = "c" ∧ ∃ tail, x.residue.toList = 'c' :: tail) ↔
      x.residue = "c" := by
    exact ⟨And.left,fun e => ⟨e,[],by rw [e]; rfl⟩⟩
  simp only [stemTest,Bool.or_eq_true,exactSix.iff_spec,exactLongA.iff_spec,
    exactAvati.iff_spec,exactIvati.iff_spec,exactReduced.iff_spec,SixStems,Initial,
    BeforeMat,AtVati,OnName,Reduced,BeforeSuffix,Ult,pg,ps,fg,m,or_assoc]
  change ((Six x ∧ (i = 0 ∨ i = 1)) ∨
    ((x.gender = .feminine ∧ x.name = true ∧ Edge x.left 'A') ∧ x.innerMatup = true ∧
       nuclei x.left ≠ 0 ∧ i = nuclei x.left - 1) ∨
    ((x.gender = .feminine ∧ x.name = true ∧ Edge x.left 'a') ∧ x.residue = "vatI" ∧
       i = size (interior x) - 1) ∨
    ((x.gender = .feminine ∧ x.name = true ∧ Edge x.left 'I') ∧ x.residue = "vatI" ∧
       i = size (interior x) - 1) ∨
    (x.key = "aYc" ∧ x.residue = "c" ∧ (∃ tail, x.residue.toList = 'c' :: tail) ∧
       x.secondary = false ∧ nuclei x.left ≠ 0 ∧ i = nuclei x.left - 1)) ↔ _
  simp only [show size (interior x) = count x from sum x,StemSite,Before,Final]
  have rc (P : Prop) : (x.residue = "c" ∧ (∃ tail, x.residue.toList = 'c' :: tail) ∧ P) ↔
      x.residue = "c" ∧ P := by rw [← and_assoc,c]
  apply or_congr_right
  simp only [and_assoc,rc]
  constructor
  · rintro (⟨g,n,e,m,u⟩ | ⟨g,n,e,r,t⟩ | ⟨g,n,e,r,t⟩ | ⟨k,r,a,u⟩)
    · exact .inl ⟨.inl ⟨g,n,e,m⟩,u⟩
    · exact .inr ⟨g,n,.inl e,r,t⟩
    · exact .inr ⟨g,n,.inr e,r,t⟩
    · exact .inl ⟨.inr ⟨k,r,a⟩,u⟩
  · rintro (⟨⟨g,n,e,m⟩|⟨k,r,a⟩,u⟩ | ⟨g,n,e|e,r,t⟩)
    · exact .inl ⟨g,n,e,m,u⟩
    · exact .inr (.inr (.inr ⟨k,r,a,u⟩))
    · exact .inr (.inl ⟨g,n,e,r,t⟩)
    · exact .inr (.inr (.inl ⟨g,n,e,r,t⟩))

def prescribed (x : Input) :=
  ((List.range (count x)).map (high x)).filter (stemTest x)

def FromStem (x : Input) (p : Pattern) :=
  ∃ i, i < count x ∧ StemSite x i ∧ p = high x i

theorem prescribed_iff (x : Input) (p : Pattern) : p ∈ prescribed x ↔ FromStem x p := by
  simp only [prescribed,List.mem_filter,List.mem_map,List.mem_range,FromStem]
  constructor
  · rintro ⟨⟨i,h,rfl⟩,t⟩
    exact ⟨i,h,(stemTest_iff x i h).mp t,rfl⟩
  · rintro ⟨i,h,s,rfl⟩
    exact ⟨⟨i,h,rfl⟩,(stemTest_iff x i h).mpr s⟩

def stems (x : Input) :=
  if (prescribed x).isEmpty then
    if x.prior.length == count x then [x.prior] else []
  else prescribed x

def Prior (x : Input) (p : Pattern) :=
  FromStem x p ∨ ((¬ ∃ q, FromStem x q) ∧ x.prior.length = count x ∧ p = x.prior)

theorem stems_iff (x : Input) (p : Pattern) : p ∈ stems x ↔ Prior x p := by
  simp only [stems,Prior,← prescribed_iff]
  cases prescribed x with
  | nil => simp
  | cons a as => simp

/-! ## Proposal generation

The following boundary is shared by every grant. There is no case
number on the matup branch. The two genitive rules compare against
the *actual* genitive plural slot. A nuṭ elsewhere is insufficient.
-/

def form (x : Input) : Form :=
  {base := stem x, ending := x.ending, key := x.key, register := x.register,
   citation := x.original, locativeStem := x.locative,
   suffix := if x.slot.isNone then .matup else .other,
   caseNo := (x.slot.map fun s => BaseToneSelection.row s.caseName).getD 0,
   strong := x.slot.any fun s => PronounScope.endingRule .ordinary ⟨x.gender,.sup s⟩}

def proposal (x : Input) : Ask := ⟨form x,acute (count x) 0⟩

def plural (x : Input) (p out : Pattern) : Plural :=
  ⟨⟨⟨form x,out⟩,p,x.nut⟩,
   if x.slot == some ⟨.genitive,.plural⟩ then .amPlural else .other,x.original⟩

def passage (x : Input) (p out : Pattern) : VedicPlural :=
  ⟨plural x p out,x.ngi,x.passage,x.citations⟩

def Live (x : Input) := x.slot ≠ none
def WeakSlot (x : Input) :=
  ∃ s, x.slot = some s ∧
    ¬ (x.gender ≠ .neuter ∧ (s.caseName = .nominative ∨
      (s.caseName = .accusative ∧ s.number ≠ .plural)))

def Indirect (x : Input) :=
  ∃ s, x.slot = some s ∧ s.caseName ≠ .nominative ∧ s.caseName ≠ .accusative

def Domain (x : Input) := 0 < count x ∧ nuclei x.ending = 1

theorem sup_iff (x : Input) : Sup (form x) ↔ Live x := by
  unfold Live Sup form
  cases x.slot with
  | none => simp
  | some s => cases s with | mk c n => cases c <;> simp [BaseToneSelection.row]

theorem weakSlot_iff (x : Input) : Weak (form x) ↔ WeakSlot x := by
  rw [Weak,sup_iff,← Bool.not_eq_true]
  cases e : x.slot <;> simp [Live,WeakSlot,form,e,PronounScope.exactSut.iff_spec,
    PronounScope.sutSpec]

theorem indirect_iff (x : Input) : Oblique (form x).caseNo ↔ Indirect x := by
  unfold Indirect form
  cases x.slot with
  | none => simp [Oblique]
  | some s => cases s with | mk c n => cases c <;> simp [BaseToneSelection.row,Oblique]

theorem peak (x : Input) (d : Domain x) :
    EndingHigh (proposal x) := by
  change nuclei x.ending ≠ 0 ∧
    count x + nuclei x.ending - 1 < count x + nuclei x.ending ∧
    acute (count x) 0 = acute (count x + nuclei x.ending - 1)
      (count x + nuclei x.ending - (count x + nuclei x.ending - 1) - 1)
  rw [d.2]
  exact ⟨by decide,by omega,by congr 1 <;> omega⟩

def Genitive (x : Input) := x.slot = some ⟨.genitive,.plural⟩ ∧ x.nut = true

theorem augmented_plural (x : Input) (p out : Pattern) (d : Domain x) :
    Augmented (plural x p out) ↔ Genitive x := by
  by_cases sl : x.slot = some ⟨.genitive,.plural⟩ <;>
    simp [Augmented,plural,Genitive,sl,form,BaseToneSelection.row,d.2]

def Brief (s : String) :=
  ∃ pre v, s.toList = pre ++ [v] ∧ v ∈ "aiufx".toList

def OptionBase (x : Input) (p : Pattern) :=
  Genitive x ∧ stem x ≠ "tisf" ∧ stem x ≠ "catasf" ∧ FinalHigh p ∧ Brief x.original

def Attested (x : Input) (out : Pattern) :=
  Genitive x ∧ x.ngi = true ∧ x.register ≠ .ordinary ∧
  (x.passage,stem x ++ x.ending,out) ∈ x.citations

def ListedStem (x : Input) :=
  (x.source = .lexeme ∧ (x.key = "idam" ∨ x.key = "ap" ∨ x.key = "pum" ∨
    x.key = "rE" ∨ x.key = "div")) ∨
  (x.source = .substitution63 ∧ (x.key = "pad" ∨ x.key = "dat" ∨ x.key = "nas" ∨
    x.key = "mAs" ∨ x.key = "hfd" ∨ x.key = "niS")) ∨ ∃ c, x.source = .uth [c]

def Possessive (x : Input) (p : Pattern) :=
  x.slot = none ∧ x.key ≠ "tri" ∧
    (x.key = "re" ∨ x.nut = true ∨ (FinalHigh p ∧ Brief (stem x)))

def License (x : Input) (p : Pattern) (r : Nat) :=
  (r = 168 ∧ Indirect x ∧ ∃ v, B131.nuclei x.locative = [v]) ∨
  (r = 170 ∧ x.register ≠ .ordinary ∧ x.key = "aYc" ∧ WeakSlot x) ∨
  (r = 171 ∧ WeakSlot x ∧ FinalHigh p ∧ ListedStem x) ∨
  (r = 176 ∧ Possessive x p) ∨
  (r = 177 ∧ OptionBase x p) ∨
  (r = 178 ∧ Attested x (acute (count x) 0)) ∨
  (r = 179 ∧ Genitive x ∧ (x.ending = "nAm" ∨ x.ending = "RAm") ∧
    (x.original = "tri" ∨ x.original = "catur"))

def numeralNam (x : Input) :=
  x.slot == some ⟨.genitive,.plural⟩ && x.nut &&
    ["nAm","RAm"].contains x.ending && afterNumber (proposal x)

def grants (x : Input) (p : Pattern) : List Nat :=
  let q := proposal x
  (if oneVowel q then [168] else []) ++
  (if vedicAnc q then [170] else []) ++
  (if additional ⟨q,x.source,p⟩ then [171] else []) ++
  (if matup ⟨q,p,x.nut⟩ then [176] else []) ++
  (if optionNam (plural x p q.out) then [177] else []) ++
  (if vedicNam (passage x p q.out) then [178] else []) ++
  (if numeralNam x then [179] else [])

theorem numeralNam_iff (x : Input) (d : Domain x) :
    numeralNam x = true ↔ Genitive x ∧ (x.ending = "nAm" ∨ x.ending = "RAm") ∧
      (x.original = "tri" ∨ x.original = "catur") := by
  have e : Numeral (form x) ↔ x.original = "tri" ∨ x.original = "catur" := by
    simp [Numeral,form]
  simp only [numeralNam,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,List.mem_cons,
    List.not_mem_nil,or_false,exactNumbers.iff_spec,AfterNumber,peak x d,and_true,
    show (proposal x).f = form x from rfl,sup_iff,e,Genitive,and_assoc]
  refine and_congr_right fun s => and_congr_right fun _ => and_congr_right fun t => ?_
  have live : Live x := by simp [Live,s]
  simp only [live,true_and]
  apply and_iff_left
  change ∃ c tail, x.ending.toList = c :: tail ∧ _
  rcases t with a | a <;> rw [a] <;> exact ⟨_,_,rfl,by decide⟩

theorem nam_iff (x : Input) (p out : Pattern) (d : Domain x)
    (k : BeforeSuffix ⟨form x,out⟩ ∨ Ult ⟨form x,out⟩) :
    optionNam (plural x p out) = true ↔ OptionBase x p := by
  rw [exactNam.iff_spec,OptionNam,augmented_plural x p out d]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => (and_iff_left k)

theorem attested_iff (x : Input) (p out : Pattern) (d : Domain x)
    (k : Ult ⟨form x,out⟩ ∨ out = p ++ [.low]) :
    vedicNam (passage x p out) = true ↔ Attested x out := by
  rw [exactVedicNam.iff_spec,VedicNam]
  change (Augmented (plural x p out) ∧ x.ngi = true ∧ x.register ≠ .ordinary ∧
      (Ult ⟨form x,out⟩ ∨ out = p ++ lows (nuclei x.ending)) ∧
      ∃ a ∈ x.citations, a.1 = x.passage ∧ a.2.1 = stem x ++ x.ending ∧ a.2.2 = out) ↔ _
  rw [augmented_plural x p out d,d.2]
  simp only [show lows 1 = [.low] from rfl,k,true_and,Attested]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨_,_,_⟩,m,rfl,rfl,rfl⟩
    exact m
  · exact fun m => ⟨_,m,rfl,rfl,rfl⟩

theorem grants_iff (x : Input) (p : Pattern) (r : Nat) (d : Domain x) :
    r ∈ grants x p ↔ License x p r := by
  have suffix : (form x).suffix = .matup ↔ x.slot = none := by simp [form]
  simp only [grants,List.mem_append,List.mem_ite_nil_right,List.mem_singleton,
    exactOblique.iff_spec,OneVowel,exactVedicAnc.iff_spec,VedicAnc,exactAdditional.iff_spec,
    Additional,exactMatup.iff_spec,Matup,peak x d,show (proposal x).f = form x from rfl,
    suffix,indirect_iff,weakSlot_iff,nam_iff x p (proposal x).out d (.inr (peak x d).2),
    attested_iff x p (proposal x).out d (.inl (peak x d).2),numeralNam_iff x d,and_true,or_assoc]
  simp only [and_comm (b := r = 168),and_comm (b := r = 170),and_comm (b := r = 171),
    and_comm (b := r = 176),and_comm (b := r = 177),and_comm (b := r = 178),
    and_comm (b := r = 179)]
  rfl

/-! ## Review of the actual proposed ending

Extract the material after the stem from the proposed new contour.
The chapter-wide veto inspects the provenance of that same grant.
The two jhal rules need a genuine case ending. In particular they
cannot cancel a matup proposal by resemblance alone.
-/

def review (x : Input) : Check :=
  let suffix := (proposal x).out.drop (seats (stem x)).length
  ⟨form x,suffix,suffix.map clearAcute⟩

def block (x : Input) (r : Nat) : Block :=
  ⟨review x,x.key,x.history,x.residue.toList.contains 'Y',x.beforeSu,r⟩

def ListedVeto (x : Input) :=
  x.key = "go" ∨ x.key = "Svan" ∨
  (x.history = .kvip ∧ (x.key = "rAj" ∨ x.key = "kf" ∨ x.key = "kft")) ∨
  (x.history = .kvin ∧ (x.key = "kruYc" ∨
    (x.key = "aYc" ∧ 'Y' ∈ x.residue.toList))) ∨
  Edge x.beforeSu 'a' ∨ Edge x.beforeSu 'A'

def Harsh (x : Input) :=
  Live x ∧ ∃ c rest, x.ending.toList = c :: rest ∧ c ∈ "JBGQDjbgqdKPCWTcwtkpSzsh".toList

def Required (x : Input) := ListedVeto x ∨ (x.key = "div" ∧ Harsh x)
def Allowed (x : Input) := Required x ∨ (x.key = "nf" ∧ Harsh x)

def stop (x : Input) (r : Nat) := suppress (block x r) || divBlock (review x)

theorem review_eq (x : Input) : review x = ⟨form x,[.udatta],[.low]⟩ := by
  have len : (seats (stem x)).length = (lows (count x)).length := by
    simp [lengthSeats,lows,count]
  unfold review proposal acute
  simp only [len,List.drop_left]
  rfl

theorem license_range (x : Input) (p : Pattern) (r : Nat) (l : License x p r) :
    161 < r ∧ r < 182 := by
  rcases l with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ |
    ⟨rfl,_⟩ <;> decide

theorem suppression_iff (x : Input) (p : Pattern) (r : Nat) (d : Domain x)
    (l : License x p r) : suppress (block x r) = true ↔ ListedVeto x := by
  have c : Classified (block x r) ↔ ListedVeto x := by
    simp only [Classified,block,List.contains_iff_mem,ListedVeto,Edge]
  obtain ⟨a,b⟩ := license_range x p r l
  rw [exactSuppression.iff_spec,Suppress,c]
  simp only [block,review_eq,a,b,true_and,show (form x).ending = x.ending from rfl,
    d.2,List.length_singleton,List.mem_singleton,← cleared_iff]
  exact and_iff_left rfl

theorem harsh_iff (x : Input) (d : Domain x) : JhalCase (review x) ↔ Harsh x := by
  simp only [review_eq,JhalCase,sup_iff,show (form x).ending = x.ending from rfl,d.2,
    List.length_singleton,List.mem_singleton,Harsh]
  simp

theorem erased (x : Input) : Cleared (review x) := by
  rw [← cleared_iff]
  rfl

theorem stop_iff (x : Input) (p : Pattern) (r : Nat) (d : Domain x)
    (l : License x p r) : stop x r = true ↔ Required x := by
  rw [stop,Bool.or_eq_true,suppression_iff x p r d l,exactDiv.iff_spec,DivBlock,
    harsh_iff x d,and_iff_left (erased x)]
  rfl

theorem canStop_iff (x : Input) (p : Pattern) (r : Nat) (d : Domain x)
    (l : License x p r) :
    (stop x r || nrOption (review x)) = true ↔ Allowed x := by
  rw [Bool.or_eq_true,stop_iff x p r d l,exactNr.iff_spec,NrOption,harsh_iff x d,
    and_iff_left (Or.inl (erased x))]
  rfl

def resolve (x : Input) (p : Pattern) (r : Nat) : List Pattern :=
  (if stop x r then [] else [(proposal x).out]) ++
  (if stop x r || nrOption (review x) then [p ++ (review x).out] else [])

def Resolution (x : Input) (p out : Pattern) :=
  (¬ Required x ∧ out = acute (count x) 0) ∨
  (Allowed x ∧ out = p ++ [.low])

theorem resolve_iff (x : Input) (p out : Pattern) (r : Nat) (d : Domain x)
    (l : License x p r) : out ∈ resolve x p r ↔ Resolution x p out := by
  simp only [resolve,List.mem_append,List.mem_ite_nil_left,List.mem_ite_nil_right,
    List.mem_singleton,canStop_iff x p r d l,stop_iff x p r d l,Resolution]
  rw [review_eq]
  rfl

/-- Stem options of 177 and 178 are separate from cancellation.
In 178 a nonfinal stem peak may survive citation matching. -/
def unshifted (x : Input) (p : Pattern) : List (Nat × Pattern) :=
  let stemFinal := acute (count x - 1) 1
  let carry := p ++ [.low]
  (if optionNam (plural x p stemFinal) then [(177,stemFinal)] else []) ++
  (if vedicNam (passage x p carry) then [(178,carry)] else [])

def Stayed (x : Input) (p : Pattern) (r : Nat) (out : Pattern) :=
  (r = 177 ∧ OptionBase x p ∧ out = acute (count x - 1) 1) ∨
  (r = 178 ∧ Attested x (p ++ [.low]) ∧ out = p ++ [.low])

theorem unshifted_iff (x : Input) (p out : Pattern) (r : Nat) (d : Domain x) :
    (r,out) ∈ unshifted x p ↔ Stayed x p r out := by
  have e : BeforeSuffix ⟨form x,acute (count x - 1) 1⟩ := by
    change count x ≠ 0 ∧ count x - 1 < count x + nuclei x.ending ∧
      acute (count x - 1) 1 =
        acute (count x - 1) (count x + nuclei x.ending - (count x - 1) - 1)
    obtain ⟨h,g⟩ := d
    exact ⟨by omega,by omega,by congr 1; omega⟩
  simp only [unshifted,List.mem_append,List.mem_ite_nil_right,List.mem_singleton,
    Prod.mk.injEq,nam_iff x p _ d (.inl e),attested_iff x p (p ++ [.low]) d (.inr rfl),
    Stayed,and_left_comm]

def attach (x : Input) (p : Pattern) :=
  ((grants x p).flatMap fun r => (resolve x p r).map (r,·)) ++ unshifted x p

def run (x : Input) : List (Pattern × Nat × Pattern) :=
  if 0 < count x ∧ nuclei x.ending = 1 then
    (stems x).flatMap fun p => (attach x p).map (p,·)
  else []

def Reading (x : Input) (p : Pattern) (r : Nat) (out : Pattern) :=
  Domain x ∧ Prior x p ∧
    ((License x p r ∧ Resolution x p out) ∨ Stayed x p r out)

theorem attach_iff (x : Input) (p out : Pattern) (r : Nat) (d : Domain x) :
    (r,out) ∈ attach x p ↔ (License x p r ∧ Resolution x p out) ∨ Stayed x p r out := by
  rw [attach,List.mem_append,unshifted_iff x p out r d]
  apply or_congr_left
  simp only [List.mem_flatMap,List.mem_map,Prod.mk.injEq,grants_iff x p _ d]
  constructor
  · rintro ⟨_,l,_,m,rfl,rfl⟩
    exact ⟨l,(resolve_iff x p _ _ d l).mp m⟩
  · rintro ⟨l,a⟩
    exact ⟨_,l,_,(resolve_iff x p _ _ d l).mpr a,rfl,rfl⟩

-- connects: Panini.Certified.AccentRemainders | Panini.Certified.PitchConditions | run_iff | Derive the prior contour at the inner boundary, then keep or cancel proposals at the next suffix with the applicable case and lexical controls.
theorem run_iff (x : Input) (p : Pattern) (r : Nat) (out : Pattern) :
    (p,r,out) ∈ run x ↔ Reading x p r out := by
  rw [run,List.mem_ite_nil_right,Reading]
  apply and_congr_right
  intro d
  simp only [List.mem_flatMap,List.mem_map,Prod.mk.injEq,stems_iff]
  constructor
  · rintro ⟨_,a,_,m,rfl,rfl⟩
    exact ⟨a,(attach_iff x _ _ _ d).mp m⟩
  · rintro ⟨a,b⟩
    exact ⟨_,a,_,(attach_iff x _ _ _ d).mpr b,rfl,rfl⟩

/-- Each actual shift proposal reaches an answer. A compulsory veto
returns the saved contour instead of deleting the whole derivation. -/
theorem continues (x : Input) (p : Pattern) (r : Nat)
    (d : Domain x) (a : p ∈ stems x) (l : r ∈ grants x p) :
    ∃ out, (p,r,out) ∈ run x := by
  have lic := (grants_iff x p r d).mp l
  have old := (stems_iff x p).mp a
  by_cases b : Required x
  · exact ⟨_,(run_iff ..).mpr ⟨d,old,.inl ⟨lic,.inr ⟨.inl b,rfl⟩⟩⟩⟩
  · exact ⟨_,(run_iff ..).mpr ⟨d,old,.inl ⟨lic,.inl ⟨b,rfl⟩⟩⟩⟩

/-- An independent high on the attached item cannot come from
retention, even if the supplied stem has a nonfinal peak. -/
theorem high_iff (x : Input) (p : Pattern) (r : Nat) :
    (∃ out, (p,r,out) ∈ run x ∧ out.getLast? = some .udatta) ↔
      Domain x ∧ Prior x p ∧ License x p r ∧ ¬ Required x := by
  simp only [run_iff,Reading,Resolution,Stayed]
  constructor
  · rintro ⟨_,⟨d,a,(⟨l,(⟨n,rfl⟩|⟨_,rfl⟩)⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩)⟩,h⟩
    · exact ⟨d,a,l,n⟩
    · simp at h
    · simp [acute,lows] at h
    · simp at h
  · rintro ⟨d,a,l,n⟩
    exact ⟨_,⟨d,a,.inl ⟨l,.inl ⟨n,rfl⟩⟩⟩,by simp [acute,lows]⟩

/-- In the optional nṛ case, the two answers always differ,
regardless of the length or contents of the old stem contour. -/
theorem both_after_nr (x : Input) (p : Pattern) (r : Nat)
    (d : Domain x) (a : Prior x p) (l : License x p r)
    (key : x.key = "nf") (onset : Harsh x) (free : ¬ ListedVeto x) :
    (p,r,acute (count x) 0) ∈ run x ∧ (p,r,p ++ [.low]) ∈ run x ∧
    acute (count x) 0 ≠ p ++ [.low] := by
  have n : ¬ Required x := by simp [Required,free,key]
  have b : Allowed x := .inr ⟨key,onset⟩
  refine ⟨(run_iff ..).mpr ⟨d,a,.inl ⟨l,.inl ⟨n,rfl⟩⟩⟩,
    (run_iff ..).mpr ⟨d,a,.inl ⟨l,.inr ⟨b,rfl⟩⟩⟩,?_⟩
  intro e
  have h := congrArg List.getLast? e
  simp [acute,lows] at h

/-- In the absence of a veto, an observed unshifted reading of 178
requires evidence for that exact contour. Evidence for a shifted
reading at the same passage cannot license it. -/
theorem retained_iff (x : Input) (p : Pattern) (free : ¬ Allowed x) :
    (p,178,p ++ [.low]) ∈ run x ↔
      Domain x ∧ Prior x p ∧ Attested x (p ++ [.low]) := by
  have diff : p ++ [.low] ≠ acute (count x) 0 := by
    intro e
    have h := congrArg List.getLast? e
    simp [acute,lows] at h
  simp [run_iff,Reading,Resolution,Stayed,diff,free]

/-! ## Checks

The div examples have *two* earlier grounds for one and the same
accent. Keeping the rule number makes it possible to see that neither
route escapes the veto. The following cases use the readings in the
local notes on 170–171 and 182–184.
-/

def dyu : Input :=
  {left := "dyu", key := "div", prior := [.udatta],
   slot := some ⟨.instrumental,.plural⟩, ending := "Bis",
   locative := "dyu", beforeSu := "div"}

def man : Input :=
  {dyu with left := "nf", key := "nf", locative := "nf", beforeSu := "nf"}

theorem jhal_controls :
    run dyu = [([.udatta],168,[.udatta,.low]),([.udatta],171,[.udatta,.low])] ∧
    run {dyu with left := "div", ending := "A", slot := some ⟨.instrumental,.singular⟩} =
      [([.udatta],168,[.low,.udatta]),([.udatta],171,[.low,.udatta])] ∧
    run man = [([.udatta],168,[.low,.udatta]),([.udatta],168,[.udatta,.low])] ∧
    run {man with ending := ""} = [] := by
  decide

def facing : Input :=
  {left := "daDI", residue := "c", key := "aYc", history := .kvin,
   slot := some ⟨.genitive,.singular⟩, register := .mantra, ending := "as",
   beforeSu := "daDyaYc"}

theorem anc_controls :
    stems facing = [[.low,.udatta]] ∧
    run facing = [([.low,.udatta],170,[.low,.low,.udatta])] ∧
    run {facing with register := .ordinary} = [] ∧
    run {facing with slot := some ⟨.nominative,.plural⟩} = [] ∧
    run {facing with secondary := true} = [] ∧
    run {facing with
      left := "prA", residue := "Yc", prior := [.udatta], beforeSu := "prAYc",
      slot := some ⟨.instrumental,.singular⟩, ending := "A"} =
      [([.udatta],170,[.udatta,.low])] := by
  decide

/-- A test of competing operations at matup. Only the second stem
reading of rāga can feed 176, and 182 sees the a of the nominative
comparison form and cancels the affix proposal on just that path. -/
def attachment : Input :=
  {left := "rAga", key := "rAga", beforeSu := "rAga", slot := none, ending := "vat"}

theorem matup_controls :
    stems attachment = [[.udatta,.low],[.low,.udatta]] ∧
    run attachment = [([.low,.udatta],176,[.low,.udatta,.low])] ∧
    run {attachment with
      left := "agni", key := "agni", prior := [.low,.udatta], beforeSu := "agni",
      ending := "mat"} = [([.low,.udatta],176,[.low,.low,.udatta])] ∧
    run {attachment with left := "tri", key := "tri", prior := [.udatta], beforeSu := "tri"} =
      [] := by
  decide

def fire : Input :=
  {left := "agnI", key := "agni", original := "agni", prior := [.low,.udatta],
   slot := some ⟨.genitive,.plural⟩, nut := true, ending := "nAm", beforeSu := "agni"}

def river : Input :=
  {fire with
    left := "nadI", key := "nadI", beforeSu := "nadI", original := "nadI",
    gender := .feminine, register := .mantra, ngi := true,
    passage := 1, citations := [(1,"nadInAm",[.low,.udatta,.low])]}

theorem genitive_controls :
    run fire = [([.low,.udatta],177,[.low,.low,.udatta]),
                ([.low,.udatta],177,[.low,.udatta,.low])] ∧
    run {fire with nut := false} = [] ∧
    run {fire with original := "agnI"} = [] ∧
    run {fire with
      left := "tisf", key := "tisf", original := "tri", beforeSu := "tisf",
      ending := "RAm", gender := .feminine} =
      [([.low,.udatta],179,[.low,.low,.udatta])] ∧
    run river = [([.low,.udatta],178,[.low,.udatta,.low])] ∧
    run {river with passage := 2} = [] := by
  decide

def nameForm (b : String) : Input :=
  {river with
    left := b, residue := "vatI", key := b ++ "vatI", beforeSu := b ++ "vatI",
    original := b ++ "vatI", innerMatup := true, name := true, prior := [], citations := []}

theorem names :
    stems (nameForm "SarA") = [[.low,.udatta,.low,.low]] ∧
    stems (nameForm "ajira") = [[.low,.low,.low,.low,.udatta]] ∧
    stems (nameForm "ahI") = [[.low,.low,.low,.udatta]] ∧
    stems (nameForm "rAjan") = [] ∧
    stems {nameForm "SarA" with innerMatup := false} = [] ∧
    stems {nameForm "munI" with name := false} = [] := by
  decide

/-- A conditional test on arbitrary evidence, without positing a
Vedic citation of the name. The ā accent two seats before the end
of the stem must be retained in the evidence for the whole word. -/
theorem name_evidence (lines : List (Nat × String × Pattern)) :
    let p : Pattern := [.low,.udatta,.low,.low]
    (p,178,p ++ [.low]) ∈ run {nameForm "SarA" with citations := lines} ↔
      (1,"SarAvatInAm",p ++ [.low]) ∈ lines := by
  let x := {nameForm "SarA" with citations := lines}
  let p : Pattern := [.low,.udatta,.low,.low]
  have free : ¬ Allowed x := by
    change ¬ Allowed (nameForm "SarA")
    simp [Allowed,Required,ListedVeto,nameForm,river,fire,Edge,← List.getLast?_eq_some_iff]
  have old : Prior x p := (stems_iff x p).mp (by exact List.mem_singleton.mpr rfl)
  have d : Domain x := ⟨by exact Nat.zero_lt_succ 3,rfl⟩
  change (p,178,p ++ [.low]) ∈ run x ↔ _
  rw [retained_iff x p free,and_iff_right d,and_iff_right old,Attested,
    and_iff_right (show Genitive x from ⟨rfl,rfl⟩),
    and_iff_right (show x.ngi = true from rfl),
    and_iff_right (show x.register ≠ .ordinary from by exact Register.noConfusion)]
  rfl

end Panini.Whole.LexicalPitchShift
