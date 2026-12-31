import Panini.Whole.Pass
import Panini.Certified.PastStems
import Panini.Certified.EchoVowels
import Panini.Certified.AugmentBans
import Panini.Certified.VerbAlternation
import Panini.Certified.StemElisions
import Panini.Certified.VedicAlternation

/-!
# Ṛ-final luṅ, register, grade and the fate of the following ending

Only bare kṛñ in making and dṛ in tearing, using the short-ṛ spelling of
the Nyāsa at 3.1.59 and the lexical keys in PastStems. Start after cli
insertion, with independently analysed third singular agent parasmaipada
or ordinary object ātmanepada. The two regular ending bodies at this
interface are t (after loss of i) and ta. The caller supplies pada
entitlement, luṅ, register, role and any further visible suffix slots.

In the agent branch the Vedic exception overrides a still available sic.
In the object branch the same lexical entries in either register take
ciṇ before ta. Only the sign surviving competition can condition grade
and the ending. The output is a projection in SLP1 with separate graded
root, bare sign body and suffix row. It records īṭ at the head of t
but abstracts from any iṭ before sic, subsequent s changes, coalescence,
the initial past augment and accent. A preserved tail records the effect
at this site, without licensing its own morphology. No claim of separate
attestation for every calculated combination. No karmakartṛ, bhāva,
independent Vedic irregularity, other 3.1.57–66 roots or other endings.

This contrasts with AccentIt's consonant-final roots with short a,
SignLoss's active plurals and AoristStem's lip and sic roots.

Kāśikā and Nyāsa, especially the contrast of akarat with akārṣīt and
the derivation of guṇa in spite of ṅ. For passive akāri and the
non-iteration in akāritarām see the third and last links.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.44.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.96.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.104.htm
-/

namespace Panini.Whole.AoristVeda
open Certified
open PastStems (Following Word)

abbrev Text := List Char
abbrev Row := List StemElisions.Slot

inductive Root where
  | make | tear
  deriving DecidableEq

def Root.key : Root → String
  | .make => "kṛñ" | .tear => "dṛ.tear"

def Root.first : Root → Char
  | .make => 'k' | .tear => 'd'

structure Input where
  root : Root
  vedic : Bool
  use : PastStems.Use := .agent
  slot : Option PastStems.Marker := some .cli
  next : Following := .lung .para .third .sg
  tail : List Text := []

def Agent (x : Input) :=
  x.use = .agent ∧ x.next = .lung .para .third .sg

def Patient (x : Input) :=
  x.use = .object ∧ x.next = .lung .middle .third .sg

def Domain (x : Input) := x.slot = some .cli ∧ (Agent x ∨ Patient x)

def guardSite (x : Input) :=
  x.slot == some .cli &&
    ((x.use == .agent && x.next == .lung .para .third .sg) ||
     (x.use == .object && x.next == .lung .middle .third .sg))

theorem guard_iff (x : Input) : guardSite x ↔ Domain x := by
  simp [guardSite, Domain, Agent, Patient]

def analysis (x : Input) : PastStems.Input :=
  { root := .lex x.root.key, form := .vocalized [.c (String.singleton x.root.first)] .rv [],
    gana := match x.root with | .make => .tan | .tear => .kri,
    meaning := x.use, current := x.slot, next := x.next, vedic := x.vedic }

inductive Sign where
  | ang | sic | cin
  deriving DecidableEq

def Sign.mark : Sign → PastStems.Marker
  | .ang => .an | .sic => .sic | .cin => .cin

def trial (x : Input) (s : Sign) := PastStems.trial (analysis x) s.mark

theorem gives (x : Input) (s : Sign) : PastStems.Gives (trial x s) s.mark :=
  (PastStems.shape_iff _ _ _ _ none).mp rfl

private theorem replacing {x : Input} (h : Domain x) : PastStems.Replacing (analysis x) := by
  refine ⟨?_, h.1⟩
  rcases h.2 with a | p
  · exact ⟨.para,.third,.sg,a.2⟩
  · exact ⟨.middle,.third,.sg,p.2⟩

theorem general {x : Input} (h : Domain x) :
    PastStems.run PastStems.sic (trial x .sic) = true :=
  (PastStems.exactSic.iff_spec _).mpr ⟨replacing h, gives x .sic⟩

theorem exception_iff {x : Input} (h : Domain x) :
    PastStems.run PastStems.vedicAn (trial x .ang) = true ↔
      Agent x ∧ x.vedic = true := by
  rw [PastStems.exactVedicAn.iff_spec]
  constructor
  · intro a
    refine ⟨?_,a.2.1⟩
    rcases h.2 with k | o
    · exact k
    · have ha : x.use = .agent ∨ x.use = .objectAgent := a.1.2
      simp [o.1] at ha
  · rintro ⟨a,v⟩
    refine ⟨⟨replacing h,Or.inl a.1⟩,v,?_,gives x .ang⟩
    cases e : x.root <;> simp [trial,PastStems.trial,analysis,e,Root.key]

theorem patient_iff {x : Input} (h : Domain x) :
    PastStems.run PastStems.cin (trial x .cin) = true ↔ Patient x := by
  rw [PastStems.exactCin.iff_spec]
  constructor
  · intro c
    rcases h.2 with a | o
    · have e : x.next = .lung .middle .third .sg := c.1.2
      simp [a.2] at e
    · exact o
  · intro o
    exact ⟨⟨h.1,o.2⟩,Or.inr (Or.inl o.1),gives x .cin⟩

/-- Only the general rule can be reached upon failure of both exceptions. -/
def choose (x : Input) : Option Sign :=
  if guardSite x then
    if PastStems.run PastStems.vedicAn (trial x .ang) then some .ang
    else if PastStems.run PastStems.cin (trial x .cin) then some .cin
    else if PastStems.run PastStems.sic (trial x .sic) then some .sic
    else none
  else none

def Permitted (x : Input) (s : Sign) :=
  x.slot = some .cli ∧
    ((Agent x ∧ x.vedic = true ∧ s = .ang) ∨
     (Agent x ∧ x.vedic = false ∧ s = .sic) ∨
     (Patient x ∧ s = .cin))

theorem choose_iff (x : Input) (s : Sign) : choose x = some s ↔ Permitted x s := by
  by_cases h : Domain x
  · have generalSite := general h
    have slot := h.1
    unfold choose
    rw [if_pos ((guard_iff x).mpr h),if_pos generalSite]
    rcases h.2 with a | o
    · have np : ¬ Patient x := by simp [Patient,a.1]
      rw [if_neg (mt (patient_iff h).mp np)]
      cases v : x.vedic
      · have n := mt (exception_iff h).mp (by simp [v])
        rw [if_neg n]
        cases s <;> simp [a,np,v,Permitted,slot]
      · rw [if_pos ((exception_iff h).mpr ⟨a,v⟩)]
        cases s <;> simp [a,np,v,Permitted,slot]
    · have na : ¬ Agent x := by simp [Agent,o.1]
      rw [if_neg (mt (exception_iff h).mp (fun q => na q.1)),if_pos ((patient_iff h).mpr o)]
      cases s <;> simp [o,na,Permitted,slot]
  · have no : ¬ Permitted x s := by
      rintro ⟨k,(⟨a,_,_⟩|⟨a,_,_⟩|⟨p,_⟩)⟩
      · exact h ⟨k,.inl a⟩
      · exact h ⟨k,.inl a⟩
      · exact h ⟨k,.inr p⟩
    simp [choose,guard_iff,h,no]

/-- No later stage can inspect the original role or choose a different sign. -/
structure Edge where
  root : Root
  sign : Sign
  vedic : Bool
  tail : List Text
  deriving DecidableEq

def edge (x : Input) (s : Sign) : Edge := ⟨x.root,s,x.vedic,x.tail⟩

def offered (x : Input) (s : Sign) := ((trial x s).out,edge x s)

def Handoff (x : Input) (w : Word) (e : Edge) :=
  ∃ s, Permitted x s ∧ offered x s = (w,e)

def select (x : Input) := (choose x).toList.map (offered x)

theorem select_iff (x : Input) (w : Word) (e : Edge) :
    (w,e) ∈ select x ↔ Handoff x w e := by
  simp [select, Handoff, List.mem_map, choose_iff]

theorem selects (x : Input) : Domain x ↔ ∃ w e, Handoff x w e := by
  constructor
  · rintro ⟨k,a|o⟩
    · cases v : x.vedic
      · exact ⟨_,_,.sic,⟨k,.inr (.inl ⟨a,v,rfl⟩)⟩,rfl⟩
      · exact ⟨_,_,.ang,⟨k,.inl ⟨a,v,rfl⟩⟩,rfl⟩
    · exact ⟨_,_,.cin,⟨k,.inr (.inr ⟨o,rfl⟩)⟩,rfl⟩
  · rintro ⟨_,_,_,⟨k,(⟨a,_,_⟩|⟨a,_,_⟩|⟨o,_⟩)⟩,_⟩
    · exact ⟨k,.inl a⟩
    · exact ⟨k,.inl a⟩
    · exact ⟨k,.inr o⟩

def start : Pass Input Word Edge := ⟨Domain,Handoff,select,select_iff,selects⟩

/-! The two candidate grades are checked in each local sound alphabet.
Both the sic test and the marked-affix test distinguish ār from ar. -/

inductive Grade where
  | guna | vrddhi
  deriving DecidableEq

def Grade.nucleus : Grade → Char
  | .guna => 'a' | .vrddhi => 'A'

def stem (r : Root) (g : Grade) : Text := [r.first,g.nucleus,'r']

def angQuery (r : Root) (g : Grade) : EchoVowels.Question :=
  ⟨⟨.other,⟨[String.singleton r.first],.vocalR,[]⟩,"aṅ"⟩,
   [String.singleton r.first, if g == .guna then "a" else "ā", "r"]⟩

def sicQuery (r : Root) (g : Grade) : AugmentBans.Request :=
  ⟨{root := .lex r.key,before := [.c (String.singleton r.first)],peak := .rv,coda := []},
   .ordinary,[.c (String.singleton r.first),.v (if g == .guna then .a else .longA),.c "r"]⟩

def cinQuery (r : Root) (g : Grade) : VerbAlternation.Site :=
  { left := [r.first], trial := 'f', right := [], out := stem r g,
    a := {cls := .ardha, tag := .cin, marks := [.nn], text := VedicAlternation.signBody .cin} }

def checkGrade (r : Root) (s : Sign) (g : Grade) :=
  match s with
  | .ang => CompoundGender.check EchoVowels.rGrade (angQuery r g)
  | .sic => AugmentBans.check AugmentBans.finalIk (sicQuery r g)
  | .cin => VerbAlternation.lastRun (cinQuery r g)

def Required : Sign → Grade
  | .ang => .guna | .sic | .cin => .vrddhi

theorem grade_iff (r : Root) (s : Sign) (g : Grade) :
    checkGrade r s g = true ↔ g = Required s := by
  cases s with
  | ang =>
    cases g <;> simp [checkGrade,EchoVowels.exactRGrade.iff_spec,EchoVowels.Graded,
      angQuery,Required]
  | sic =>
    cases g <;> simp [checkGrade,AugmentBans.exactFinalIk.iff_spec,AugmentBans.FinalIk,
      AugmentBans.Active,AugmentBans.Ik,AugmentBans.Uk,AugmentBans.Strengthened,
      AugmentBans.Vrd,sicQuery,Required]
  | cin =>
    cases g <;> simp [checkGrade,VerbAlternation.exactLast.iff_spec,VerbAlternation.Last,
      VerbAlternation.Marked,VerbAlternation.RaisedSite,VerbAlternation.Raised,cinQuery,
      stem,Grade.nucleus,Required]

def grades (e : Edge) := [Grade.guna,.vrddhi].filter (checkGrade e.root e.sign)

theorem one_grade (e : Edge) : grades e = [Required e.sign] := by
  cases h : e.sign <;> simp [grades,h,List.filter_cons,grade_iff,Required]

def body : Sign → Text
  | .ang => VedicAlternation.signBody .ang
  | .sic => VedicAlternation.signBody .sic
  | .cin => VedicAlternation.signBody .cin

def original : Sign → Text
  | .cin => ['t','a'] | _ => ['t']

def deleteQuery (e : Edge) : StemElisions.Row :=
  ⟨if e.sign == .cin then .cin else .other, original e.sign :: e.tail,
    .luk :: e.tail.map StemElisions.Slot.visible⟩

def augmentQuery (e : Edge) (g : Grade) : VerbAlternation.Boundary :=
  {word := String.mk (stem e.root g ++ body e.sign),
   a := {cls := .sarva, text := original e.sign, tin := true},
   out := 'I' :: original e.sign, sic := e.sign == .sic, vedic := e.vedic}

def row (e : Edge) (g : Grade) : Row :=
  if StemElisions.afterCin (deleteQuery e) then (deleteQuery e).out
  else
    let q := augmentQuery e g
    .visible (if VerbAlternation.asRun q then q.out else q.a.text) ::
      e.tail.map StemElisions.Slot.visible

theorem delete_iff (e : Edge) :
    StemElisions.afterCin (deleteQuery e) = true ↔ e.sign = .cin := by
  rw [StemElisions.exactAfterCin.iff_spec]
  cases s : e.sign <;> simp [StemElisions.AfterCin,deleteQuery,s]
  exact ⟨_,_,⟨rfl,rfl⟩,rfl⟩

theorem insert_iff (e : Edge) (g : Grade) :
    VerbAlternation.asRun (augmentQuery e g) = true ↔ e.vedic = false ∧ e.sign = .sic := by
  rw [VerbAlternation.exactAs.iff_spec]
  have no : (augmentQuery e g).word ≠ "as" := by
    change String.mk (stem e.root g ++ body e.sign) ≠ "as"
    cases h : e.root <;> cases hs : e.sign <;> cases g <;> decide
  have st : VerbAlternation.Single {cls := .sarva,text := ['t'],tin := true} :=
    ⟨rfl,'t',by decide,rfl⟩
  rw [VerbAlternation.AsEnding, or_iff_right no]
  cases h : e.sign <;> simp [augmentQuery,h,original,st,VerbAlternation.Adds]

/-- Vedic sic would call for a separate 7.3.97 analysis. The first
pass proves it cannot supply that case here. -/
def Coherent (e : Edge) := e.sign = .sic → e.vedic = false

def ending : Sign → StemElisions.Slot
  | .ang => .visible ['t']
  | .sic => .visible ['I','t']
  | .cin => .luk

-- connects: Panini.Certified.StemElisions | Panini.Certified.VerbAlternation | row_eq | Resolve loss of ta before testing a remaining single consonant for īṭ and retain the entire outer row.
theorem row_eq (e : Edge) (g : Grade) (h : Coherent e) :
    row e g = ending e.sign :: e.tail.map StemElisions.Slot.visible := by
  unfold row
  by_cases c : e.sign = .cin
  · rw [if_pos ((delete_iff e).mpr c)]
    simp [deleteQuery,c,ending]
  · rw [if_neg (mt (delete_iff e).mp c)]
    by_cases s : e.sign = .sic
    · have ins := (insert_iff e g).mpr ⟨h s,s⟩
      simp only [ins,if_true]
      simp [augmentQuery,s,original,ending]
    · have ins := mt (insert_iff e g).mp (fun q => s q.2)
      have a : e.sign = .ang := by cases he : e.sign <;> simp_all
      simp only [if_neg ins]
      simp [augmentQuery,a,original,ending]

structure Outcome where
  base : Text
  sign : Text
  suffixes : Row
  deriving DecidableEq

def realize (e : Edge) (g : Grade) : Outcome :=
  ⟨stem e.root g,body e.sign,row e g⟩

/-- The observational criterion spells out both grade and residue.
The sign and ending cells are separate even when the latter is silent. -/
def Expected (r : Root) (tail : List Text) (s : Sign) : Outcome :=
  let keep := tail.map StemElisions.Slot.visible
  match s with
  | .ang => ⟨[r.first,'a','r'],['a'],.visible ['t'] :: keep⟩
  | .sic => ⟨[r.first,'A','r'],['s'],.visible ['I','t'] :: keep⟩
  | .cin => ⟨[r.first,'A','r'],['i'],.luk :: keep⟩

theorem realize_eq (e : Edge) (h : Coherent e) :
    realize e (Required e.sign) = Expected e.root e.tail e.sign := by
  unfold realize
  rw [row_eq e _ h]
  cases e.sign <;> rfl

def finish (e : Edge) :=
  if e.sign == .sic && e.vedic then []
  else (grades e).map fun g => (g,realize e g)

def Later (e : Edge) (g : Grade) (o : Outcome) :=
  Coherent e ∧ g = Required e.sign ∧ o = Expected e.root e.tail e.sign

theorem finish_eq (e : Edge) (h : Coherent e) :
    finish e = [(Required e.sign,Expected e.root e.tail e.sign)] := by
  have no : ¬ (e.sign == .sic && e.vedic) = true := by
    rw [Bool.and_eq_true, beq_iff_eq]
    exact fun a => Bool.noConfusion ((h a.1).symm.trans a.2)
  simp [finish,no,one_grade,realize_eq e h]

theorem finish_iff (e : Edge) (g : Grade) (o : Outcome) :
    (g,o) ∈ finish e ↔ Later e g o := by
  by_cases h : Coherent e
  · simp [finish_eq e h,Later,h]
  · have p : e.sign = .sic ∧ e.vedic = true := by
      cases hs : e.sign <;> cases hv : e.vedic <;> simp_all [Coherent]
    simp [finish,p.1,p.2,Later,h]

theorem finishes (e : Edge) : Coherent e ↔ ∃ g o, Later e g o :=
  ⟨fun h => ⟨_,_,h,rfl,rfl⟩,fun ⟨_,_,h,_,_⟩ => h⟩

def lastStage : Pass Edge Grade Outcome := ⟨Coherent,Later,finish,finish_iff,finishes⟩

theorem coherent {x : Input} {s : Sign} (h : Permitted x s) : Coherent (edge x s) := by
  change s = .sic → x.vedic = false
  rcases h.2 with ⟨_,_,rfl⟩|⟨_,v,rfl⟩|⟨_,rfl⟩
  · intro h
    contradiction
  · exact fun _ => v
  · intro h
    contradiction

theorem safe : start.Feeds lastStage := by
  rintro x w e ⟨s,p,he⟩
  have eq : edge x s = e := congrArg Prod.snd he
  rw [← eq]
  exact coherent p

def grammar := start.chain lastStage safe

-- connects: Panini.Certified.PastStems | Panini.Certified.EchoVowels | trace_iff | The winning cli proposal carries the lexical host to the grade test, where only aṅ can license ar.
theorem trace_iff (x : Input) (w : Word) (e : Edge) (g : Grade) (o : Outcome) :
    ((w,e,g),o) ∈ grammar.run x ↔ Handoff x w e ∧ Later e g o :=
  grammar.checked x (w,e,g) o

/-- The outcome detects the actual marked proposal even after erasure.
In particular the common ār of sic and ciṇ does not collapse their rows. -/
theorem read_back {x : Input} {w : Word} {e : Edge} {g : Grade} {o : Outcome}
    (h : ((w,e,g),o) ∈ grammar.run x) :
    w.slot = e.sign.mark ∧ w.left = PastStems.spell (analysis x).form ∧
    (w.slot = .an ↔ g = .guna) ∧
    (w.slot = .cin ↔ o.suffixes.head? = some .luk) ∧
    (w.slot = .sic ↔ o.suffixes.head? = some (.visible ['I','t'])) := by
  obtain ⟨⟨s,_,he⟩,_,hg,ho⟩ := (trace_iff x w e g o).mp h
  have hw : w = (trial x s).out := (congrArg Prod.fst he).symm
  have hd : e = edge x s := (congrArg Prod.snd he).symm
  rw [hg,ho,hd,hw]
  cases s <;> simp [trial,PastStems.trial,PastStems.execute,PastStems.shape,edge,
    Sign.mark,Required,Expected]

theorem continues {x : Input} {w : Word} {e : Edge} (h : (w,e) ∈ select x) :
    ∃ g o, ((w,e,g),o) ∈ grammar.run x := start.continues lastStage safe h

theorem progress (x : Input) : Domain x ↔ grammar.run x ≠ [] := grammar.productive x

theorem outputs (x : Input) :
    grammar.outputs x = (choose x).toList.map (Expected x.root x.tail) := by
  rw [grammar,Pass.outputs_chain]
  change ((select x).map Prod.snd).flatMap lastStage.outputs = _
  unfold select
  cases h : choose x with
  | none => rfl
  | some s =>
    have good := coherent ((choose_iff x s).mp h)
    change ((finish (edge x s)).map Prod.snd ++ []) = [Expected x.root x.tail s]
    rw [finish_eq _ good]
    rfl

/-- No computational predicate or intermediate licence occurs here. -/
def Result (x : Input) (o : Outcome) :=
  x.slot = some .cli ∧
    ((Agent x ∧ x.vedic = true ∧ o = Expected x.root x.tail .ang) ∨
     (Agent x ∧ x.vedic = false ∧ o = Expected x.root x.tail .sic) ∨
     (Patient x ∧ o = Expected x.root x.tail .cin))

-- connects: Panini.Certified.PastStems | Panini.Certified.AugmentBans | forms_iff | Only the ordinary active reading reaches final-ik strengthening before sic. The two exceptions differ in both the grade trigger and fate of the ending.
theorem forms_iff (x : Input) (o : Outcome) :
    o ∈ grammar.outputs x ↔ Result x o := by
  rw [outputs,List.mem_map]
  simp only [Option.mem_toList,Option.mem_def,choose_iff]
  constructor
  · rintro ⟨s,⟨k,⟨a,v,rfl⟩|⟨a,v,rfl⟩|⟨p,rfl⟩⟩,rfl⟩
    · exact ⟨k,.inl ⟨a,v,rfl⟩⟩
    · exact ⟨k,.inr (.inl ⟨a,v,rfl⟩)⟩
    · exact ⟨k,.inr (.inr ⟨p,rfl⟩)⟩
  · rintro ⟨k,⟨a,v,rfl⟩|⟨a,v,rfl⟩|⟨p,rfl⟩⟩
    · exact ⟨.ang,⟨k,.inl ⟨a,v,rfl⟩⟩,rfl⟩
    · exact ⟨.sic,⟨k,.inr (.inl ⟨a,v,rfl⟩)⟩,rfl⟩
    · exact ⟨.cin,⟨k,.inr (.inr ⟨p,rfl⟩)⟩,rfl⟩

/-- Three proposal tests at most, two grade candidates, one suffix-row
decision and no recursion through a deleted ending. -/
theorem bounded (x : Input) : (grammar.run x).length ≤ 1 := by
  have h : (grammar.outputs x).length ≤ 1 := by
    rw [outputs,List.length_map]
    cases choose x <;> simp
  simpa only [Pass.outputs,List.length_map] using h

def active (r : Root) (v : Bool) (t : List Text := []) : Input :=
  {root := r, vedic := v, tail := t}

def passive (r : Root) (v : Bool) (t : List Text := []) : Input :=
  {root := r, vedic := v, use := .object, next := .lung .middle .third .sg, tail := t}

-- connects: Panini.Certified.PastStems | Panini.Certified.VerbAlternation | contrast | A Vedic change of sign removes the sic environment for īṭ even though the general candidate succeeds in isolation.
theorem contrast (r : Root) (t : List Text) :
    PastStems.run PastStems.sic (trial (active r true t) .sic) = true ∧
    grammar.outputs (active r true t) ≠ grammar.outputs (active r false t) := by
  refine ⟨general ⟨rfl,.inl ⟨rfl,rfl⟩⟩,?_⟩
  have v := (choose_iff (active r true t) .ang).mpr ⟨rfl,.inl ⟨⟨rfl,rfl⟩,rfl,rfl⟩⟩
  have b := (choose_iff (active r false t) .sic).mpr
    ⟨rfl,.inr (.inl ⟨⟨rfl,rfl⟩,rfl,rfl⟩)⟩
  rw [outputs,outputs,v,b]
  simp [Expected,active]

-- connects: Panini.Certified.PastStems | Panini.Certified.StemElisions | passive_row | The object reading selects ciṇ and deletes exactly ta in either register, even with an arbitrary remaining suffix sequence.
theorem passive_row (r : Root) (v : Bool) (t : List Text) :
    grammar.outputs (passive r v t) =
      [⟨[r.first,'A','r'],['i'],.luk :: t.map StemElisions.Slot.visible⟩] := by
  have c := (choose_iff (passive r v t) .cin).mpr
    ⟨rfl,.inr (.inr ⟨⟨rfl,rfl⟩,rfl⟩)⟩
  rw [outputs,c]
  rfl

theorem samples :
    grammar.outputs (active .make true) = [⟨"kar".toList,['a'],[.visible ['t']]⟩] ∧
    grammar.outputs (active .make false) = [⟨"kAr".toList,['s'],[.visible ['I','t']]⟩] ∧
    grammar.outputs (active .tear true) = [⟨"dar".toList,['a'],[.visible ['t']]⟩] ∧
    grammar.outputs (passive .make false ["tarAm".toList]) =
      [⟨"kAr".toList,['i'],[.luk,.visible "tarAm".toList]⟩] := by decide

theorem controls :
    grammar.outputs {active .make true with slot := some .sic} = [] ∧
    grammar.outputs {passive .tear true with next := .lung .para .second .pl} = [] ∧
    grammar.outputs {active .make true with use := .object} = [] ∧
    grammar.outputs {passive .make true with use := .objectAgent} = [] ∧
    ⟨"kAr".toList,['s'],[.visible ['I','t']]⟩ ∉ grammar.outputs (active .make true) ∧
    ⟨"kAr".toList,['i'],[.visible ['t','a']]⟩ ∉ grammar.outputs (passive .make false) :=
  by decide

end Panini.Whole.AoristVeda
