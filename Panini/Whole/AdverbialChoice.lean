import Panini.Certified.AdverbialChanges
import Panini.Certified.SpecialRelations
import Panini.Certified.Interpretation
import Panini.Certified.RootChanges

/-!
# Two sup positions around the taddhitas of 5.4.40–67

Which endings remain when a choice has been made? Tasi is licensed
*after* the case ending. That ending is then internal to the new
prātipadika. The new, external sup is a different occurrence whose
case and number need not agree with the first. It undergoes luk on
the avyaya branch. The praise suffixes just above the boundary supply
a control even if the prior layers contain an indeclinable derivative.
We also apply 5.4.51 to the selected cvi host before removing sup.

Use the complete analyzed frame and SLP1 segmentation in
Certified.AdverbialChanges, with a nonempty list of lexical members.
The numeral, amount, action link, prior state and already doubled echo
are upstream analyses. For 5.4.56 the frame must name a single lexical
stem, and its ending is the case of the equivalent nominal. Extra uses
require citations in that reading. The trace distinguishes grounds
even when they yield the same answer. A phrase leaves realization to
the free construction. Here it never enters derivative inflection.

This is a union of local offers, before external competitors. Assume
the derived nominal receives the supplied outer sup, with no special
aluk provision or independent avyaya designation. We stop at structural
pieces, retaining technical affixes. No marker deletion, tasil substitution,
other vowel changes, accent, word junction or verb realization.

See the Kāśikā readings documented at Certified.AdverbialChanges and
Certified.SpecialRelations.Usage.exactTra, the enumeration adopted in
Certified.Interpretation.exactIndeclinable, and the two luk environments
at Certified.RootChanges.exactInternal and exactAvyaya.
https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/चतुर्थः_पादः
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.56.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.38.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
-/

namespace Panini.Whole.AdverbialChoice
open Certified AdverbialChanges
open SpecialRelations

structure Input where
  frame : Frame
  outer : Case
  number : Count
  history : List Interpretation.Layer := []
  corpus : List Usage.Citation := []

abbrev Ticket := Nat × Result

/-- Keep the licensing site with the entire pre-luk output. -/
def collect (n : Nat) (f : Frame) (inside free : Bool)
    (choices : Frame → List Suffix) : List Ticket :=
  (generate f inside free (choices f)).map (fun r => (n,r))

theorem collect_iff (n k : Nat) (f : Frame) (inside free : Bool)
    (choices : Frame → List Suffix) (r : Result) :
    (k,r) ∈ collect n f inside free choices ↔
      k = n ∧ AdverbialChanges.run inside free choices ⟨f,r⟩ = true := by
  simp only [collect,List.mem_map,Prod.mk.injEq,AdverbialChanges.run,List.contains_iff_mem]
  constructor
  · rintro ⟨q,h,rfl,rfl⟩
    exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨_,h,rfl,rfl⟩

def single (n : Nat) (f : Frame) (inside : Bool) (s : Suffix) (test : Frame → Bool) :=
  collect n f inside true (fun u => if test u then [s] else [])

theorem single_iff (n k : Nat) (f : Frame) (inside : Bool) (s : Suffix)
    (test : Frame → Bool) (r : Result) :
    (k,r) ∈ single n f inside s test ↔ k = n ∧ offer inside s test ⟨f,r⟩ = true :=
  collect_iff ..

def afterCase (n : Nat) (f : Frame) (c : Case) (test : Frame → Bool) :=
  single n f true .tasi (fun u => u.ending == c && test u)

theorem afterCase_iff (n k : Nat) (f : Frame) (c : Case) (test : Frame → Bool) (r : Result) :
    (k,r) ∈ afterCase n f c test ↔ k = n ∧ tasi c test ⟨f,r⟩ = true :=
  single_iff ..

def withDo (n : Nat) (f : Frame) (test : Frame → Bool) :=
  single n f false .dac (fun u => u.verb == .kr && test u)

theorem withDo_iff (n k : Nat) (f : Frame) (test : Frame → Bool) (r : Result) :
    (k,r) ∈ withDo n f test ↔ k = n ∧ withKr test ⟨f,r⟩ = true :=
  single_iff ..

def early (f : Frame) :=
  collect 40 f false false clay ++ collect 41 f false false hymn ++
  single 42 f false .shas amount ++ single 43 f false .shas distribution ++
  afterCase 44 f .fifth prati ++ afterCase 45 f .fifth source ++
  afterCase 46 f .third esteem ++ afterCase 47 f .third deficiency ++
  afterCase 48 f .sixth side ++ afterCase 49 f .sixth treatment

def Early (k : Nat) (q : Query) :=
  (k = 40 ∧ ClayPraise q) ∨ (k = 41 ∧ VedicPraise q) ∨
  (k = 42 ∧ AuspiciousAmount q) ∨ (k = 43 ∧ Distributed q) ∨
  (k = 44 ∧ WithPrati q) ∨ (k = 45 ∧ FromSource q) ∨
  (k = 46 ∧ Appraisal q) ∨ (k = 47 ∧ Shortcoming q) ∨
  (k = 48 ∧ Partisanship q) ∨ (k = 49 ∧ Medical q)

theorem early_iff (f : Frame) (k : Nat) (r : Result) :
    (k,r) ∈ early f ↔ Early k ⟨f,r⟩ := by
  simp only [early,Early,List.mem_append,collect_iff,single_iff,afterCase_iff,
    exactClay.iff_spec,exactHymn.iff_spec,exactAmount.iff_spec,exactDistribution.iff_spec,
    exactPrati.iff_spec,exactSource.iff_spec,exactAppraisal.iff_spec,
    exactShortcoming.iff_spec,exactSide.iff_spec,exactTreatment.iff_spec,or_assoc]

def transformations (f : Frame) :=
  single 50 f false .cvi cvi ++ collect 52 f false true wholly ++
  collect 53 f false true throughout ++ single 54 f false .sati controlled ++
  collect 55 f false true transfer

def Changes (k : Nat) (q : Query) :=
  (k = 50 ∧ Becoming q) ∨ (k = 52 ∧ AdverbialChanges.Whole q) ∨
  (k = 53 ∧ Pervasive q) ∨ (k = 54 ∧ UnderControl q) ∨ (k = 55 ∧ DueGift q)

theorem transformations_iff (f : Frame) (k : Nat) (r : Result) :
    (k,r) ∈ transformations f ↔ Changes k ⟨f,r⟩ := by
  simp only [transformations,Changes,List.mem_append,collect_iff,single_iff,
    exactBecoming.iff_spec,exactWhole.iff_spec,exactPervasive.iff_spec,
    exactControl.iff_spec,exactTransfer.iff_spec,or_assoc]

def late (f : Frame) :=
  single 57 f false .dac echo ++ withDo 58 f furrow ++ withDo 59 f multiple ++
  withDo 60 f postpone ++ withDo 61 f wound ++ withDo 62 f remove ++
  withDo 63 f please ++ withDo 64 f oppose ++ withDo 65 f spit ++
  withDo 66 f truth ++ withDo 67 f tonsure

def Late (k : Nat) (q : Query) :=
  (k = 57 ∧ Echoed q) ∨ (k = 58 ∧ Plough q) ∨ (k = 59 ∧ RepeatedPlough q) ∨
  (k = 60 ∧ TimePassing q) ∨ (k = 61 ∧ Wounding q) ∨ (k = 62 ∧ Extraction q) ∨
  (k = 63 ∧ Compliance q) ∨ (k = 64 ∧ Displeasure q) ∨ (k = 65 ∧ Roasting q) ∨
  (k = 66 ∧ WithoutOath q) ∨ (k = 67 ∧ Shaving q)

theorem late_iff (f : Frame) (k : Nat) (r : Result) :
    (k,r) ∈ late f ↔ Late k ⟨f,r⟩ := by
  simp only [late,Late,List.mem_append,single_iff,withDo_iff,exactEcho.iff_spec,
    exactPlough.iff_spec,exactRepeated.iff_spec,exactDelay.iff_spec,exactWounding.iff_spec,
    exactExtraction.iff_spec,exactCompliance.iff_spec,exactDispleasure.iff_spec,
    exactRoasting.iff_spec,exactWithoutOath.iff_spec,exactShaving.iff_spec,or_assoc]


/-! Independent trā under 56. On the nominal branch, the role stays
with the unextended alternative. The derivative has no internal sup. -/

def useCase : Case → Usage.Case
  | .second => .acc | .seventh => .loc | _ => .other

def request (x : Input) (key : String) (a : Usage.Result) : Usage.Request :=
  ⟨key,useCase x.frame.ending,x.corpus,a⟩

def customary (x : Input) : List Ticket :=
  match x.frame.parts with
  | [w] =>
    (if Usage.tra (request x w (.nominal w (useCase x.frame.ending)))
       then [(56,.phrase)] else []) ++
    (if Usage.tra (request x w (.derivative w "trA"))
       then [(56,attach x.frame false .tra)] else [])
  | _ => []

def Cited (x : Input) (w : String) :=
  (x.frame.ending = .second ∨ x.frame.ending = .seventh) ∧
    (w = "deva" ∨ w = "manuzya" ∨ w = "puruza" ∨ w = "puru" ∨ w = "martya" ∨
      Usage.Witness (request x w (.derivative w "trA")))

def UsageGround (x : Input) (r : Result) :=
  ∃ w, x.frame.parts = [w] ∧ Cited x w ∧ Allows ⟨x.frame,r⟩ false .tra

private theorem role_iff (c : Case) :
    (useCase c = .acc ∨ useCase c = .loc) ↔ c = .second ∨ c = .seventh := by
  cases c <;> simp [useCase]

private theorem nominal_iff (x : Input) (w : String) :
    Usage.tra (request x w (.nominal w (useCase x.frame.ending))) = true ↔ Cited x w := by
  rw [Usage.exactTra.iff_spec]
  simp only [Usage.TraSpec,request,Cited,role_iff,true_or,and_true]
  rfl

private theorem derivative_iff (x : Input) (w : String) :
    Usage.tra (request x w (.derivative w "trA")) = true ↔ Cited x w := by
  rw [Usage.exactTra.iff_spec]
  simp [Usage.TraSpec,request,Cited,role_iff]

theorem customary_iff (x : Input) (k : Nat) (r : Result) :
    (k,r) ∈ customary x ↔ k = 56 ∧ UsageGround x r := by
  have e : Allows ⟨x.frame,r⟩ false .tra ↔
      r = .phrase ∨ r = attach x.frame false .tra := by
    simp only [Allows,Attached,attach,material]
    apply or_congr_right
    constructor
    · rintro ⟨w,rfl,h⟩
      rw [Result.derived.injEq,← List.reverse_inj,h]
      simp
    · rintro rfl
      exact ⟨_,rfl,by simp⟩
  unfold customary
  split
  · rename_i w h
    simp only [List.mem_append,List.mem_ite_nil_right,List.mem_singleton,
      Prod.mk.injEq,nominal_iff,derivative_iff,UsageGround,h,List.cons.injEq,
      and_true,e]
    constructor
    · rintro (⟨c,rfl,rfl⟩|⟨c,rfl,rfl⟩)
      · exact ⟨rfl,w,rfl,c,.inl rfl⟩
      · exact ⟨rfl,w,rfl,c,.inr rfl⟩
    · rintro ⟨rfl,_,rfl,c,(rfl|rfl)⟩
      · exact .inl ⟨c,rfl,rfl⟩
      · exact .inr ⟨c,rfl,rfl⟩
  · rename_i h
    simp only [List.not_mem_nil,false_iff,UsageGround]
    exact fun ⟨_,w,hw,_⟩ => h w hw

def choices (x : Input) : List Ticket :=
  if x.frame.parts.isEmpty then []
  else early x.frame ++ transformations x.frame ++ customary x ++ late x.frame

def Licensed (x : Input) (k : Nat) (r : Result) :=
  let q : Query := ⟨x.frame,r⟩
  x.frame.parts ≠ [] ∧
    (Early k q ∨ Changes k q ∨ (k = 56 ∧ UsageGround x r) ∨ Late k q)

-- connects: Panini.Certified.AdverbialChanges | Panini.Certified.SpecialRelations | choices_iff | The controlled gift and the case-specific usage ground can license the same trā attachment independently.
theorem choices_iff (x : Input) (k : Nat) (r : Result) :
    (k,r) ∈ choices x ↔ Licensed x k r := by
  by_cases h : x.frame.parts = []
  · simp [choices,Licensed,h]
  · simp [choices,Licensed,h,early_iff,transformations_iff,customary_iff,late_iff,or_assoc]


/-! 5.4.51 edits only the last member and only with cvi. The negative
branch of the relation requires that *no* edited output is licensed. -/

abbrev Word := List Piece

def trial (f : Frame) : Word :=
  match f.parts.reverse with
  | [] => []
  | key :: prior => prior.reverse.map Piece.nominal ++
      [.nominal (key.dropRight 1),.affix .cvi]

def rewriteTest (f : Frame) (w : Word) :=
  .derived w == attach f false .cvi && trim ⟨⟨f,.derived (trial f)⟩,.cvi⟩

def revised (f : Frame) (w : Word) := if rewriteTest f w then trial f else w

def Replacement (f : Frame) (w z : Word) :=
  Attached ⟨f,.derived w⟩ false .cvi ∧ Loss ⟨⟨f,.derived z⟩,.cvi⟩

def Revised (f : Frame) (w z : Word) :=
  Replacement f w z ∨ ((¬ ∃ v, Replacement f w v) ∧ z = w)

private theorem loss_forces (f : Frame) (z : Word) (h : Loss ⟨⟨f,.derived z⟩,.cvi⟩) :
    z = trial f := by
  obtain ⟨_,_,_,prior,key,stripped,hp,hk,he⟩ := h
  have e : key.dropRight 1 = stripped := by
    rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      decide
  change f.parts = prior ++ [key] at hp
  rw [Result.derived.inj he]
  simp [trial,hp,e]

theorem replacement_iff (f : Frame) (w z : Word) :
    Replacement f w z ↔ rewriteTest f w = true ∧ z = trial f := by
  have a : Attached ⟨f,.derived w⟩ false .cvi ↔ Result.derived w = attach f false .cvi := by
    simp [Attached,attach,material]
  rw [Replacement,a,rewriteTest,Bool.and_eq_true,beq_iff_eq,exactLoss.iff_spec]
  constructor
  · rintro ⟨he,h⟩
    obtain rfl := loss_forces f z h
    exact ⟨⟨he,h⟩,rfl⟩
  · rintro ⟨⟨he,h⟩,rfl⟩
    exact ⟨he,h⟩

theorem revised_iff (f : Frame) (w z : Word) :
    Revised f w z ↔ z = revised f w := by
  simp only [Revised,replacement_iff,revised]
  cases rewriteTest f w <;> simp

/-! Every sup in the granted word is internal. The new, outside
ending is introduced separately and has its own decision. -/

def caseOf : Case → RootChanges.GrCase
  | .first => .first | .second => .second | .third => .third | .fourth => .fourth
  | .fifth => .fifth | .sixth => .sixth | .seventh => .seventh

def numberOf : Count → RootChanges.Number
  | .one => .sg | .two => .du | .many => .pl

def target : Piece → RootChanges.Suffix
  | .sup c n => .sup (caseOf c) (numberOf n)
  | _ => .other

def keep (p : Piece) :=
  !RootChanges.internalLuk ⟨target p,.pratipadika,.luk⟩

inductive Inside : Word → Word → Prop where
  | nil : Inside [] []
  | nominal {w v} (k) : Inside w v → Inside (.nominal k :: w) (.nominal k :: v)
  | lose {w v} (c n) : Inside w v → Inside (.sup c n :: w) v
  | affix {w v} (s) : Inside w v → Inside (.affix s :: w) (.affix s :: v)

theorem keep_iff (p : Piece) : keep p = true ↔ ∀ c n, p ≠ .sup c n := by
  simp only [keep,Bool.not_eq_true',← Bool.not_eq_true,RootChanges.exactInternal.iff_spec]
  cases p <;> simp [RootChanges.internalSpec,target]

theorem inside_iff (w v : Word) : Inside w v ↔ v = w.filter keep := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | nominal _ _ ih | affix _ _ ih | lose _ _ _ ih =>
      simp [List.filter_cons,keep_iff,ih]
  · rintro rfl
    induction w with
    | nil => exact .nil
    | cons p w ih =>
      cases p with
      | nominal k => simpa [List.filter_cons,keep_iff] using Inside.nominal k ih
      | sup c n => simpa [List.filter_cons,keep_iff] using Inside.lose c n ih
      | affix s => simpa [List.filter_cons,keep_iff] using Inside.affix s ih


private theorem interval {x : Input} {k : Nat} {r : Result} (h : Licensed x k r) :
    40 ≤ k ∧ k ≤ 67 := by
  rcases h.2 with e|c|⟨rfl,_⟩|l
  · rcases e with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|
      ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  · rcases c with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  · decide
  · rcases l with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|
      ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide

/-- The earlier cvi of 50 is retained in 52–53. A gift can keep
the control suffix of 54 alongside the new trā. -/
def issuer (k : Nat) (w : Word) :=
  if (k = 52 ∨ k = 53) ∧ w.getLast? = some (.affix .cvi) then 50
  else if k = 55 ∧ w.getLast? = some (.affix .sati) then 54
  else k

def layers (x : Input) (k : Nat) (w : Word) :=
  x.history ++ [Interpretation.Layer.taddhita ⟨5,4,issuer k w⟩]

def outerLuk (x : Input) (k : Nat) (w : Word) :=
  let h := if Interpretation.classify (layers x k w) then
    RootChanges.Host.otherAvyaya else .other
  RootChanges.avyayaBase ⟨h,false,target (.sup x.outer x.number),.luk⟩

private theorem listed_iff (k : Nat) (w : Word) (hk : 40 ≤ k ∧ k ≤ 67) :
    Interpretation.listed ⟨5,4,issuer k w⟩ ↔ 42 ≤ k := by
  simp [Interpretation.listed,Catalog.Ref.mk.injEq]
  unfold issuer
  split
  · omega
  · split <;> omega

-- connects: Panini.Certified.Interpretation | Panini.Certified.RootChanges | outer_iff | In this interval only praise stays outside the avyaya class. Inner history cannot change the fate of the new sup.
theorem outer_iff (x : Input) (k : Nat) (w : Word) (hk : 40 ≤ k ∧ k ≤ 67) :
    outerLuk x k w = true ↔ 42 ≤ k := by
  have hc : Interpretation.classify (layers x k w) = true ↔ 42 ≤ k := by
    rw [Interpretation.exactIndeclinable.iff_spec,← listed_iff k w hk]
    constructor
    · rintro ⟨p,b,h,hb⟩
      have e : Catalog.Ref.mk 5 4 (issuer k w) = b := by
        simpa [layers] using congrArg List.getLast? h
      exact e.symm ▸ hb
    · exact fun h => ⟨_,_,rfl,h⟩
  simp only [outerLuk,RootChanges.exactAvyaya.iff_spec,RootChanges.avyayaSpec,hc,target]
  by_cases h : 42 ≤ k <;> simp [h]

def finish (x : Input) (k : Nat) : Result → Result
  | .phrase => .phrase
  | .derived w =>
    let body := (revised x.frame w).filter keep
    .derived (if outerLuk x k w then body else body ++ [.sup x.outer x.number])

def Finish (x : Input) (k : Nat) : Result → Result → Prop
  | .phrase, y => y = .phrase
  | .derived w, y =>
    ∃ z v, Revised x.frame w z ∧ Inside z v ∧
      ((k < 42 ∧ y = .derived (v ++ [.sup x.outer x.number])) ∨
       (42 ≤ k ∧ y = .derived v))

theorem finish_iff (x : Input) (k : Nat) (r y : Result) (h : Licensed x k r) :
    Finish x k r y ↔ y = finish x k r := by
  have bounds := interval h
  cases r with
  | phrase => rfl
  | derived w =>
    simp only [Finish,finish,revised_iff,inside_iff,outer_iff x k w bounds,
      exists_eq_left]
    by_cases h : 42 ≤ k
    · simp [h,Nat.not_lt.mpr h]
    · simp [h,Nat.lt_of_not_ge h]

/-- A trace retains the offered material, even if a sup has since
disappeared. Each trace includes the licensing ground. -/
abbrev Trace := Nat × Result × Result

def trace (x : Input) : List Trace :=
  (choices x).map fun t => (t.1,t.2,finish x t.1 t.2)

theorem trace_iff (x : Input) (k : Nat) (r y : Result) :
    (k,r,y) ∈ trace x ↔ Licensed x k r ∧ Finish x k r y := by
  rw [trace,List.mem_map]
  constructor
  · rintro ⟨⟨k,r⟩,h,e⟩
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    have g := (choices_iff x k r).mp h
    exact ⟨g,(finish_iff _ _ _ _ g).mpr rfl⟩
  · rintro ⟨h,a⟩
    rw [(finish_iff _ _ _ _ h).mp a]
    exact ⟨(k,r),(choices_iff ..).mpr h,rfl⟩

def outputs (x : Input) := (trace x).map (fun t => t.2.2)

def Derives (x : Input) (y : Result) :=
  ∃ k r, Licensed x k r ∧ Finish x k r y

-- connects: Panini.Certified.AdverbialChanges | Panini.Certified.RootChanges | outputs_iff | Tasi requires a case ending before internal luk, and its derived host then loses the outer sup.
-- connects: Panini.Certified.SpecialRelations | Panini.Certified.Interpretation | outputs_iff | The trā route from attested usage enters the avyaya interval independently of the controlled gift.
theorem outputs_iff (x : Input) (y : Result) : y ∈ outputs x ↔ Derives x y := by
  rw [outputs,List.mem_map]
  constructor
  · rintro ⟨⟨k,r,y⟩,h,rfl⟩
    exact ⟨k,r,(trace_iff ..).mp h⟩
  · rintro ⟨k,r,h⟩
    exact ⟨(k,r,y),(trace_iff ..).mpr h,rfl⟩


/-- Seeing a surviving final sup recovers *both* the licensing interval
and the original outside slot. It cannot be the old case before tasi. -/
def Visible (y : Result) (c : Case) (n : Count) :=
  ∃ front, y = .derived (front ++ [.sup c n])

theorem visible_iff (x : Input) (k : Nat) (r y : Result) (c : Case) (n : Count)
    (h : (k,r,y) ∈ trace x) :
    Visible y c n ↔ (k = 40 ∨ k = 41) ∧ c = x.outer ∧ n = x.number := by
  obtain ⟨g,f⟩ := (trace_iff ..).mp h
  have hk := interval g
  cases r with
  | phrase =>
    have ng : ¬ (k = 40 ∨ k = 41) := by
      rintro (rfl|rfl) <;>
        simp [Licensed,Early,Changes,Late,ClayPraise,VedicPraise,Attached] at g
    change y = .phrase at f
    simp [Visible,f,ng]
  | derived w =>
    rcases f with ⟨z,v,_,hv,(⟨a,rfl⟩|⟨a,rfl⟩)⟩
    · have hlow : k = 40 ∨ k = 41 := by omega
      simp only [Visible,hlow,true_and,Result.derived.injEq]
      constructor
      · rintro ⟨front,e⟩
        have last := congrArg List.getLast? e.symm
        simpa using last
      · rintro ⟨rfl,rfl⟩
        exact ⟨v,rfl⟩
    · have hhigh : ¬ (k = 40 ∨ k = 41) := by omega
      rw [iff_false_intro (not_and_of_not_left _ hhigh),iff_false]
      rintro ⟨front,e⟩
      have endSup : Piece.sup c n ∈ v := by rw [Result.derived.inj e]; simp
      rw [(inside_iff ..).mp hv,List.mem_filter] at endSup
      exact (keep_iff _).mp endSup.2 c n rfl


/-! Concrete controls. The old and new slots deliberately disagree.
A new praise affix also hides any inner avyaya history. -/

private def clayInput : Input :=
  {frame := {parts := ["mfd"], praise := true}, outer := .third, number := .two,
   history := [.taddhita ⟨5,4,42⟩]}

theorem praise_boundary :
    outputs clayInput =
      [.derived [.nominal "mfd",.affix .sa,.sup .third .two],
       .derived [.nominal "mfd",.affix .sna,.sup .third .two]] ∧
    outputs {clayInput with frame := {parts := ["vfka"], praise := true, vedic := true}} =
      [.derived [.nominal "vfka",.affix .til,.sup .third .two]] ∧
    outputs {clayInput with frame := {parts := ["vfka"], praise := true}} = [] := by
  decide

private def village : Input :=
  {frame := {parts := ["grAma"], role := .source, ending := .fifth, count := .many},
   outer := .third, number := .one}

theorem source_slots :
    trace village =
      [(45,.phrase,.phrase),
       (45,.derived [.nominal "grAma",.sup .fifth .many,.affix .tasi],
           .derived [.nominal "grAma",.affix .tasi])] ∧
    outputs {village with frame.verb := .jahati} = [] ∧
    outputs {village with frame.verb := .jihite} =
      [.phrase,.derived [.nominal "grAma",.affix .tasi]] ∧
    outputs {village with frame.ending := .third} = [] := by
  decide

private def share : Input :=
  {frame := {parts := ["eka"], role := .object, numeral := true, distributive := true,
             ending := .second, count := .many}, outer := .first, number := .one}

theorem numeral_base :
    trace share =
      [(43,.phrase,.phrase),
       (43,.derived [.nominal "eka",.affix .shas],.derived [.nominal "eka",.affix .shas])] ∧
    outputs {share with frame.role := .nonKaraka} = [] := by
  decide

private def conversion : Input :=
  {frame := {parts := ["dur","manas"], verb := .bhu, changeRole := .subject,
             previously := some false, subsequently := true, entireSubstance := true},
   outer := .first, number := .one}

theorem selected_loss :
    outputs conversion =
      [.phrase,.derived [.nominal "dur",.nominal "mana",.affix .cvi],
       .phrase,.derived [.nominal "dur",.nominal "manas",.affix .sati],
       .derived [.nominal "dur",.nominal "mana",.affix .cvi]] ∧
    outputs {conversion with frame.previously := none} = [] := by
  decide

private def gift : Input :=
  {frame := {parts := ["deva"], ending := .second, verb := .sampad,
             owner := some 1, referent := 2, control := some (1,2), giftDue := some (1,2)},
   outer := .seventh, number := .many}

private def grounds (x : Input) := (trace x).map fun t => (t.1,t.2.2)

/-- A mismatch of the thing due removes 55 alone. Changing the case
of the equivalent nominal can separately remove 56. -/
theorem independent_tra :
    let s := Result.derived [.nominal "deva",.affix .sati]
    let t := Result.derived [.nominal "deva",.affix .tra]
    grounds gift = [(54,.phrase),(54,s),(55,.phrase),(55,s),(55,t),(56,.phrase),(56,t)] ∧
    grounds {gift with frame.giftDue := some (1,3)} =
      [(54,.phrase),(54,s),(56,.phrase),(56,t)] ∧
    grounds {gift with frame.ending := .sixth} =
      [(54,.phrase),(54,s),(55,.phrase),(55,s),(55,t)] := by
  decide

private def cited : Input :=
  {frame := {parts := ["rAjan"], ending := .seventh}, outer := .first, number := .one,
   corpus := [⟨"rAjan",.loc,"rAjantrA".toList⟩]}

-- Synthetic corpus checks matching of the supplied role and spelling.
theorem usage_control :
    outputs cited = [.phrase,.derived [.nominal "rAjan",.affix .tra]] ∧
    outputs {cited with frame.ending := .second} = [] ∧
    outputs {cited with corpus := [⟨"rAjan",.loc,"rAjasAt".toList⟩]} = [] := by
  decide

private def sound : Input :=
  {frame := {parts := ["Karawa","Karawa"], sound := .indistinctEcho, verb := .bhu},
   outer := .first, number := .one}

theorem dac_conditions :
    outputs sound = [.phrase,.derived [.nominal "Karawa",.nominal "Karawa",.affix .dac]] ∧
    outputs {sound with frame.withIti := true} = [] ∧
    outputs {sound with frame := {parts := ["bIja"],verb := .bhu,action := .ploughing}} = [] ∧
    outputs {sound with frame := {parts := ["bIja"],verb := .kr,action := .ploughing}} =
      [.phrase,.derived [.nominal "bIja",.affix .dac]] ∧
    outputs {sound with frame := {parts := ["satya"],verb := .kr,action := .oath}} = [] := by
  decide

end Panini.Whole.AdverbialChoice
