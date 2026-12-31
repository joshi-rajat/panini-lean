import Panini.Certified.Schools
import Panini.Certified.UsageLimits
import Panini.Whole.Pass

/-!
# Four place-name readings through suffix choice, loss and direct naming

The input is a proposed naming analysis in the derivative branch of 4.1.82.
The inherited cases of 4.2.67–70 and competitors of 71–74 feed 75–91.
The changed sense at śeṣe (92) is a boundary. Residual derivatives 93–110,
other river formations, marker stripping, grading, accent and external
inflection are outside this pass. Inputs use Schools' SLP1 citations and
IAST marked suffixes. The caller supplies segmentation, derivational
history, lexical memberships and conventions, never the pending suffix.
An existing pending field is overwritten on every query about loss.

Follow the Kāśikā, especially the roṇī compound, suvāstu exception,
śirīṣa's overt alternatives, the audumbara counterexample and the six
forms counted at 83. As in B076 the scope for rivers is the explicit
suvāstvādi exception or a conventionally attested matup name. Elsewhere
special affixes compete as a set. The ordinary stream survives beside
them for conventional loss or optional loss of aṇ. Use readings with no
other cross-class conflicts, in particular no mixed janapada/special
entry and only the two classes kumudaFirst and varaha at śarkarā in the
six-form reading. Gaṇa evidence is for this reading, not raw substring
matching or mechanical membership in every variant list.

The final review follows the Kāśikā and Nyāsa on 1.2.53–54, with the
Tattvabodhinī limitation to 81–82. The motivation of the proposed
derivative is distinguished from what the name actually conveys.
A failed review leaves the provisional analysis available for later
work. It does not establish a convention or an inflected word.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.81.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.53.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.54.htm
-/

namespace Panini.Whole.SchoolPlace

open Certified Certified.Schools
open Certified.Associations (Frame Related linked_iff)
open Batch.B007 (Features)
open Batch.B075 (Fact)

structure Request where
  frame : Frame
  site : Place
  citation : String
  register : UsageLimits.Register := []
  conveyed : List Fact := []

def Request.stem (q : Request) := q.frame.source.stem

def Qualified (q : Request) :=
  Related q.frame (geo.row q.site) ∧ geo.meaning q.site

def ask (q : Request) (p : Selection Place) (s : String) : Bool :=
  propose geo p ⟨q.frame,q.site,(q.frame.source.token,q.stem,.add s)⟩

private theorem ask_iff {ref : String} {p : Selection Place}
    {P : String → Place → String → Prop}
    (h : RuleExact ref (propose geo p) (Accepts geo P)) (q : Request) (s : String) :
    ask q p s = true ↔ Qualified q ∧ P q.stem q.site s := by
  simp [ask,h.iff_spec,Accepts,Law,Qualified,Request.stem,and_assoc]

/-- Use the appropriate one of the four inherited meaning instructions,
including the actual nominal ending and dependency. -/
def enters (q : Request) :=
  ask q (byGround [.present]) "aṇ" || ask q (byGround [.agent,.cause]) "aṇ" ||
  ask q (byGround [.resident]) "aṇ" || ask q (byGround [.nearby]) "aṇ"

theorem enters_iff (q : Request) : enters q = true ↔ Qualified q := by
  simp only [enters,Bool.or_eq_true,ask_iff exactContent,ask_iff exactFoundation,
    ask_iff exactResidence,ask_iff exactVicinity,and_true,← and_or_left]
  constructor
  · exact And.left
  · intro h
    refine ⟨h,?_⟩
    have g := h.2.2.2
    rcases g with a|a|a|a|a
    · exact .inl (.inl (.inl a))
    · exact .inl (.inl (.inr (.inl a)))
    · exact .inl (.inl (.inr (.inr a)))
    · exact .inl (.inr a)
    · exact .inr a

/-- Eliminate a local question at the actual source, so lists from
different prescriptions can be combined without enumerating strings. -/
private theorem menu_iff {ref : String} {m : Menu Place}
    {P : String → Place → Act → Prop}
    (h : RuleExact ref (Schools.run geo m) (Law geo P))
    (q : Request) (hq : Qualified q) (a : Act) :
    a ∈ m q.stem q.site ↔ P q.stem q.site a := by
  have l := (linked_iff ..).mpr hq.1
  have g := (geo.check _).mpr hq.2
  have e := h.iff_spec ⟨q.frame,q.site,(q.frame.source.token,q.stem,a)⟩
  simpa [Schools.run,derive,Law,l,g,hq.1,hq.2,Request.stem] using e

private theorem suffix_iff {ref : String} {p : Selection Place}
    {P : String → Place → String → Prop}
    (h : RuleExact ref (propose geo p) (Accepts geo P))
    (q : Request) (hq : Qualified q) (s : String) :
    s ∈ p q.stem q.site ↔ P q.stem q.site s := by
  have l := (linked_iff ..).mpr hq.1
  have g := (geo.check _).mpr hq.2
  simpa [ask,propose,Schools.run,derive,l,g,hq,Request.stem] using ask_iff h q s

def Shift (q : Request) :=
  UClass q.stem ∨
  (∃ k, q.site.matupBase = some k ∧ 3 ≤ (Batch.B078.vowels k.toList).length) ∨
  (q.site.feature = .well ∧ 3 ≤ (Batch.B078.vowels q.stem.toList).length) ∨
  (q.site.feature = .well ∧ q.site.bankOfVipash = .north) ∨
  .sankala ∈ q.site.classes ∨
  (q.site.feminine = true ∧
    (q.site.region = .sauvira ∨ q.site.region = .salva ∨ q.site.region = .east))

def Restore (q : Request) :=
  .suvastu ∈ q.site.classes ∨ (q.stem = "roRI" ∨ q.site.finalMember = some "roRI") ∨
  Penultimate q.stem 'k'

def shift (q : Request) :=
  ask q fromU "añ" || ask q possessive "añ" || ask q wells "añ" ||
  ask q vipash "añ" || ask q (listed .sankala "añ") "añ" || ask q regional "añ"

def restore (q : Request) :=
  ask q (listed .suvastu "aṇ") "aṇ" || ask q roni "aṇ" || ask q withK "aṇ"

def ordinary (q : Request) : String :=
  if restore q then "aṇ" else if shift q then "añ" else "aṇ"

def Ordinary (q : Request) (t : String) :=
  (t = "añ" ∧ Shift q ∧ ¬Restore q) ∨ (t = "aṇ" ∧ (Restore q ∨ ¬Shift q))

theorem ordinary_iff (q : Request) (hq : Qualified q) (t : String) :
    Ordinary q t ↔ t = ordinary q := by
  have s : shift q = true ↔ Shift q := by
    simp only [shift,Shift,Bool.or_eq_true,ask_iff exactPlaceU,ask_iff exactInnerCount,
      ask_iff exactWell,ask_iff exactVipash,ask_iff exactSankala,ask_iff exactRegional,
      hq,true_and,and_true,or_assoc]
  have r : restore q = true ↔ Restore q := by
    simp only [restore,Restore,Bool.or_eq_true,ask_iff exactSuvastu,ask_iff exactRoni,
      ask_iff exactPlaceK,hq,true_and,and_true,or_assoc]
  unfold Ordinary ordinary
  rw [← s,← r]
  cases restore q <;> cases shift q <;> simp

/-- All matched rows survive together. In particular keep augmented
cha and plain cha distinct. -/
def specials (q : Request) : List Act :=
  let k := q.stem
  let p := q.site
  ((parallel k p ++ gravelPair k p ++ listed .madhu "matup" k p ++
    rushes k p ++ reeds k p ++ crest k p ++ listed .utkara "cha" k p).map Act.add) ++
    withKuk k p

def Special (q : Request) (a : Act) :=
  (∃ t, ((∃ g ∈ q.site.classes, Assigned g t) ∨
    (q.stem = "SarkarA" ∧ (t = "ṭhak" ∨ t = "cha")) ∨
    (.madhu ∈ q.site.classes ∧ t = "matup") ∨
    ((q.stem = "kumuda" ∨ q.stem = "naqa" ∨ q.stem = "vetasa") ∧ t = "ḍmatup") ∨
    ((q.stem = "naqa" ∨ q.stem = "SAda") ∧ t = "ḍvalac") ∨
    (q.stem = "SiKA" ∧ t = "valac") ∨
    (.utkara ∈ q.site.classes ∧ t = "cha")) ∧ Act.add t = a) ∨
    KukResult q.stem a

theorem specials_iff (q : Request) (hq : Qualified q) (a : Act) :
    a ∈ specials q ↔ Special q a := by
  simp only [specials,Special,List.mem_append,List.mem_map,
    suffix_iff exactParallel q hq,suffix_iff exactGravelPair q hq,
    suffix_iff exactMadhu q hq,suffix_iff exactRushes q hq,
    suffix_iff exactReeds q hq,suffix_iff exactCrest q hq,
    suffix_iff exactUtkara q hq,menu_iff exactKuk q hq,or_assoc]

def rivers (q : Request) :=
  (listed .suvastu "aṇ" q.stem q.site ++ river q.stem q.site).map Act.add

def RiverReading (q : Request) (a : Act) :=
  (.suvastu ∈ q.site.classes ∧ a = .add "aṇ") ∨
  (.suvastu ∉ q.site.classes ∧ (∃ w ∈ q.site.names, q.site.matupStem = some w) ∧
    a = .add "matup")

theorem rivers_iff (q : Request) (hq : Qualified q) (hr : q.site.feature = .river)
    (a : Act) : a ∈ rivers q ↔ RiverReading q a := by
  simp only [rivers,List.mem_map,List.mem_append,suffix_iff exactSuvastu q hq,
    suffix_iff exactRiver q hq,hr,true_and]
  constructor
  · rintro ⟨t,(⟨h,rfl⟩|⟨h,m,rfl⟩),rfl⟩
    · exact .inl ⟨h,rfl⟩
    · exact .inr ⟨h,m,rfl⟩
  · rintro (⟨h,rfl⟩|⟨h,m,rfl⟩)
    · exact ⟨_,.inl ⟨h,rfl⟩,rfl⟩
    · exact ⟨_,.inr ⟨h,m,rfl⟩,rfl⟩

/-! ## Loss with the suffix supplied by the preceding choice -/

def pending (q : Request) (t : String) : Request :=
  {q with site := {q.site with pending := some t}}

def Mandatory (q : Request) :=
  (q.site.feature = .janapada ∧ q.stem ∈ q.site.names) ∨ .varana ∈ q.site.classes

def suppress (q : Request) (t : String) :=
  let p := (pending q t).site
  (regionalName q.stem p ++ varana q.stem p).contains (.lup t)

theorem suppress_iff (q : Request) (hq : Qualified q) (t : String) :
    suppress q t = true ↔ Mandatory q := by
  have hp : Qualified (pending q t) := hq
  change (regionalName (pending q t).stem (pending q t).site ++
    varana (pending q t).stem (pending q t).site).contains (.lup t) = true ↔ _
  rw [List.contains_iff_mem,List.mem_append,menu_iff exactJanapada _ hp,
    menu_iff exactVarana _ hp]
  simp [pending,Request.stem,Mandatory]

def VariableLoss (q : Request) (t : String) := q.stem = "SarkarA" ∧ t = "aṇ"

def options (q : Request) (t : String) :=
  gravel (pending q t).stem (pending q t).site

theorem options_iff (q : Request) (hq : Qualified q) (t : String) (a : Act) :
    a ∈ options q t ↔ VariableLoss q t ∧ (a = .add t ∨ a = .lup t) := by
  have hp : Qualified (pending q t) := hq
  rw [options,menu_iff exactGravel _ hp]
  by_cases h : t = "aṇ" <;> simp [VariableLoss,pending,Request.stem,h]

private theorem empty_iff {α : Type} {xs : List α} {P : α → Prop}
    (e : ∀ a, a ∈ xs ↔ P a) : xs = [] ↔ ¬∃ a, P a := by
  constructor
  · rintro h ⟨a,ha⟩
    have m := (e a).mpr ha
    simp [h] at m
  · intro h
    apply Classical.byContradiction
    intro ne
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ne
    exact h ⟨a,(e a).mp ha⟩

def regular (q : Request) : List Act :=
  let t := ordinary q
  if suppress q t then [.lup t]
  else if options q t = [] then
    if specials q = [] then [.add t] else []
  else options q t

def Regular (q : Request) (a : Act) :=
  ∃ t, Ordinary q t ∧
    ((Mandatory q ∧ a = .lup t) ∨
     (¬Mandatory q ∧ ((VariableLoss q t ∧ (a = .add t ∨ a = .lup t)) ∨
      (¬VariableLoss q t ∧ (¬∃ b, Special q b) ∧ a = .add t))))

theorem regular_iff (q : Request) (hq : Qualified q) (a : Act) :
    a ∈ regular q ↔ Regular q a := by
  have e : options q (ordinary q) = [] ↔ ¬VariableLoss q (ordinary q) := by
    rw [empty_iff (options_iff q hq (ordinary q))]
    constructor
    · exact fun h v => h ⟨_,v,.inl rfl⟩
    · exact fun h ⟨_,v,_⟩ => h v
  have f := empty_iff (specials_iff q hq)
  simp only [Regular,ordinary_iff q hq,exists_eq_left,regular]
  by_cases m : suppress q (ordinary q) = true
  · simp [m,(suppress_iff q hq _).mp m]
  have nm := mt (suppress_iff q hq _).mpr m
  by_cases v : options q (ordinary q) = []
  · by_cases s : specials q = []
    · simp [m,nm,v,e.mp v,s,f.mp s]
    · simp [m,nm,v,e.mp v,s,mt f.mpr s]
  have hv : VariableLoss q (ordinary q) := Classical.byContradiction (mt e.mpr v)
  simp [m,nm,v,hv,options_iff q hq]

def Eligible (q : Request) :=
  Qualified q ∧ (q.site.feature = .river →
    .suvastu ∈ q.site.classes ∨ ∃ w ∈ q.site.names, q.site.matupStem = some w)

def Licensed (q : Request) (a : Act) :=
  Qualified q ∧ ((q.site.feature = .river ∧ RiverReading q a) ∨
    (q.site.feature ≠ .river ∧ (Regular q a ∨ Special q a)))

def choices (q : Request) : List Act :=
  if enters q then
    if q.site.feature = .river then rivers q else regular q ++ specials q
  else []

theorem choices_iff (q : Request) (a : Act) :
    a ∈ choices q ↔ Licensed q a := by
  by_cases h : enters q = true
  · have hq := (enters_iff q).mp h
    by_cases r : q.site.feature = .river
    · simp [choices,h,r,rivers_iff q hq r,Licensed,hq]
    · simp [choices,h,r,regular_iff q hq,specials_iff q hq,Licensed,hq]
  · simp [choices,h,Licensed,mt (enters_iff q).mpr h]

theorem progress (q : Request) : Eligible q ↔ ∃ a, Licensed q a := by
  constructor
  · rintro ⟨hq,rr⟩
    by_cases r : q.site.feature = .river
    · by_cases s : .suvastu ∈ q.site.classes
      · exact ⟨_,hq,.inl ⟨r,.inl ⟨s,rfl⟩⟩⟩
      · exact ⟨_,hq,.inl ⟨r,.inr ⟨s,(rr r).resolve_left s,rfl⟩⟩⟩
    by_cases special : ∃ a, Special q a
    · obtain ⟨a,ha⟩ := special
      exact ⟨a,hq,.inr ⟨r,.inr ha⟩⟩
    have ho := (ordinary_iff q hq _).mpr rfl
    by_cases m : Mandatory q
    · exact ⟨_,hq,.inr ⟨r,.inl ⟨_,ho,.inl ⟨m,rfl⟩⟩⟩⟩
    by_cases v : VariableLoss q (ordinary q)
    · exact ⟨_,hq,.inr ⟨r,.inl ⟨_,ho,.inr ⟨m,.inl ⟨v,.inl rfl⟩⟩⟩⟩⟩
    · exact ⟨_,hq,.inr ⟨r,.inl ⟨_,ho,.inr ⟨m,.inr ⟨v,special,rfl⟩⟩⟩⟩⟩
  · rintro ⟨a,hq,ha⟩
    refine ⟨hq,fun r => ?_⟩
    rcases ha with ⟨_,⟨s,_⟩|⟨_,m,_⟩⟩ | ⟨nr,_⟩
    · exact .inl s
    · exact .inr m
    · exact (nr r).elim

/-- Carry the original source unchanged into the review of the
actual operation. Every licensed choice has a continuation. -/
def formation : Pass Request Unit (Request × Act) where
  accepts := Eligible
  allows q _ x := x.1 = q ∧ Licensed q x.2
  run q := (choices q).map fun a => ((),q,a)
  checked := by
    rintro q ⟨⟩ ⟨r,a⟩
    simp only [List.mem_map,Prod.mk.injEq,choices_iff,true_and]
    constructor
    · rintro ⟨_,h,rfl,rfl⟩
      exact ⟨rfl,h⟩
    · rintro ⟨rfl,h⟩
      exact ⟨_,h,rfl,rfl⟩
  progress := by
    intro q
    rw [progress]
    constructor
    · rintro ⟨a,h⟩
      exact ⟨(),(q,a),rfl,h⟩
    · rintro ⟨_,x,_,h⟩
      exact ⟨_,h⟩

/-! ## Reconsider just the conventional silent derivations -/

abbrev Revision := UsageLimits.History × UsageLimits.Policy

def name (q : Request) : UsageLimits.Designation := ⟨q.citation,q.frame.focus⟩

def motivation (q : Request) : Fact :=
  let b := match q.site.matupBase with
    | none => Batch.B075.Base.plain q.stem.toList
    | some k => Batch.B075.Base.matup k.toList
  match q.site.ground with
  | .present => .present b
  | .agent | .cause => .madeBy b
  | .resident => .homeOf b
  | .nearby | .other => .near b

/-- Only the janapada distinction is read by 1.2.54. The other
constructor represents the complement of that test here. -/
def issue (q : Request) (t : String) (z : Revision) : UsageLimits.Place where
  register := q.register
  name := name q
  kind := if q.site.feature = .janapada then .janapada else .other
  varanadi := q.site.classes.contains .varana
  conveyed := q.conveyed
  before := .derived q.stem (motivation q) t .taddhitaLup
  result := z

def Registered (q : Request) (z : Revision) :=
  UsageLimits.Unmotivated q.conveyed ∧ q.stem = q.citation ∧
  ∃ f, (name q,f) ∈ q.register ∧ z = (.direct q.citation,.lexical f)

/-- The provisional reading is stored only to initialize the question.
The enumerator in UsageLimits is independent of the proposed result. -/
def revisions (q : Request) (t : String) :=
  UsageLimits.reconsider (issue q t
    (.derived q.stem (motivation q) t .taddhitaLup,.byReferent))

private theorem revisions_iff (q : Request) (t : String) (hm : Mandatory q) (z : Revision) :
    z ∈ revisions q t ↔ Registered q z := by
  have h : (issue q t z).kind = .janapada ∨ (issue q t z).varanadi = true := by
    rcases hm with ⟨k,_⟩|v
    · exact .inl (by simp [issue,k])
    · exact .inr (List.contains_iff_mem.mpr v)
  have e := UsageLimits.exactDispense.iff_spec (issue q t z)
  rw [UsageLimits.omitLup,List.contains_iff_mem,UsageLimits.directNaming] at e
  change (issue q t z).result ∈ UsageLimits.reconsider (issue q t z) ↔ _
  rw [e]
  simp only [h,true_and]
  simp [issue,Registered,name]

def review (q : Request) : Act → List Revision
  | .lup t => if suppress q t then revisions q t else []
  | _ => []

def Direct (q : Request) (a : Act) (z : Revision) :=
  (∃ t, a = .lup t) ∧ Mandatory q ∧ Registered q z

theorem review_iff (q : Request) (hq : Qualified q) (a : Act) (z : Revision) :
    z ∈ review q a ↔ Direct q a z := by
  cases a with
  | lup t =>
    by_cases hm : suppress q t = true
    · have m := (suppress_iff q hq _).mp hm
      simp [review,hm,Direct,m,revisions_iff q t m]
    · simp [review,hm,Direct,mt (suppress_iff q hq _).mpr hm]
  | _ => simp [review,Direct]

inductive Outcome where
  | provisional (a : Act)
  | lexical (z : Revision)
  deriving DecidableEq

def evaluate (q : Request) (a : Act) : List Outcome :=
  if review q a = [] then [.provisional a] else (review q a).map Outcome.lexical

def Effective (q : Request) (a : Act) (o : Outcome) :=
  ((¬∃ z, Direct q a z) ∧ o = .provisional a) ∨
  ∃ z, Direct q a z ∧ o = .lexical z

theorem evaluate_iff (q : Request) (hq : Qualified q) (a : Act) (o : Outcome) :
    o ∈ evaluate q a ↔ Effective q a o := by
  have e := empty_iff (review_iff q hq a)
  by_cases h : review q a = []
  · have none : ∀ z, ¬Direct q a z := fun z hz => e.mp h ⟨z,hz⟩
    simp [evaluate,h,Effective,none]
  · simp only [evaluate,if_neg h,List.mem_map,Effective,mt e.mpr h,
      false_and,false_or,review_iff q hq,eq_comm (a := o)]

def reconsideration : Pass (Request × Act) Unit Outcome where
  accepts x := Qualified x.1
  allows x _ o := Qualified x.1 ∧ Effective x.1 x.2 o
  run x := if enters x.1 then (evaluate x.1 x.2).map fun o => ((),o) else []
  checked := by
    rintro ⟨q,a⟩ ⟨⟩ o
    by_cases h : enters q = true
    · have hq := (enters_iff q).mp h
      simp [h,hq,evaluate_iff q hq]
    · simp [h,mt (enters_iff q).mpr h]
  progress := by
    rintro ⟨q,a⟩
    constructor
    · intro hq
      by_cases h : ∃ z, Direct q a z
      · obtain ⟨z,hz⟩ := h
        exact ⟨(),_,hq,.inr ⟨z,hz,rfl⟩⟩
      · exact ⟨(),_,hq,.inl ⟨h,rfl⟩⟩
    · rintro ⟨_,_,hq,_⟩
      exact hq

theorem continues : formation.Feeds reconsideration := by
  rintro q _ ⟨r,a⟩ ⟨hr,ha⟩
  change r = q at hr
  subst r
  exact ha.1

/-- Two acyclic stages. Each scans only finite lists of memberships,
sounds, choices and registrations. There is no feedback from reviewing
a name into the choice of a new suffix. -/
def grammar := formation.chain reconsideration continues

def Reading (q : Request) (o : Outcome) := ∃ a, Licensed q a ∧ Effective q a o

-- connects: Panini.Certified.Schools | Panini.Certified.UsageLimits | complete | The same linked source determines the winning suffix, any loss, and whether a registered direct name displaces that derivation.
theorem complete (q : Request) (o : Outcome) :
    o ∈ grammar.outputs q ↔ Reading q o := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨_,⟨r,a⟩,_⟩,⟨hr,ha⟩,_,he⟩
    change r = q at hr
    subst r
    exact ⟨a,ha,he⟩
  · rintro ⟨a,ha,he⟩
    exact ⟨((),(q,a),()),⟨rfl,ha⟩,ha.1,he⟩

theorem productive (q : Request) : grammar.run q ≠ [] ↔ Eligible q :=
  (grammar.productive q).symm

/-- Loss identifies the winning underlying affix even when several
special competitors are audible. Only the conventional and śarkarā
grounds can produce this history. -/
theorem loss_iff (q : Request) (t : String) :
    Licensed q (.lup t) ↔ Qualified q ∧ q.site.feature ≠ .river ∧
      Ordinary q t ∧ (Mandatory q ∨ VariableLoss q t) := by
  have noRiver : ¬RiverReading q (.lup t) := by simp [RiverReading]
  have noSpecial : ¬Special q (.lup t) := by simp [Special,KukResult]
  simp only [Licensed,noRiver,noSpecial,and_false,false_or,or_false,Regular]
  constructor
  · rintro ⟨hq,nr,s,hs,⟨m,he⟩|⟨_,⟨v,he⟩|⟨_,_,he⟩⟩⟩
    · cases he
      exact ⟨hq,nr,hs,.inl m⟩
    · rcases he with h|h
      · contradiction
      · cases h
        exact ⟨hq,nr,hs,.inr v⟩
    · contradiction
  · rintro ⟨hq,nr,ht,p⟩
    refine ⟨hq,nr,t,ht,?_⟩
    by_cases m : Mandatory q
    · exact .inl ⟨m,rfl⟩
    · exact .inr ⟨m,.inl ⟨p.resolve_left m,.inr rfl⟩⟩

/-- Observing a direct name eliminates the intermediate suffix
existential altogether. Optional loss alone never yields this result. -/
theorem lexical_iff (q : Request) (z : Revision) :
    .lexical z ∈ grammar.outputs q ↔ Qualified q ∧ q.site.feature ≠ .river ∧
      Mandatory q ∧ Registered q z := by
  rw [complete]
  constructor
  · rintro ⟨a,ha,⟨_,he⟩|⟨z',⟨⟨t,rfl⟩,m,k⟩,e⟩⟩
    · contradiction
    · cases e
      obtain ⟨hq,nr,_⟩ := (loss_iff q t).mp ha
      exact ⟨hq,nr,m,k⟩
  · rintro ⟨hq,nr,m,k⟩
    have ho := (ordinary_iff q hq _).mpr rfl
    exact ⟨_,(loss_iff q _).mpr ⟨hq,nr,ho,.inl m⟩,
      .inr ⟨z,⟨⟨_,rfl⟩,m,k⟩,rfl⟩⟩

theorem provisional_iff (q : Request) (a : Act) :
    .provisional a ∈ grammar.outputs q ↔ Licensed q a ∧ ¬∃ z, Direct q a z := by
  simp [complete,Reading,Effective]

/-- Agreement for every modifier path uses the lexical registration
of this very designation, independently of both prior controllers. -/
theorem agreement (q : Request) (w : String) (p : UsageLimits.Policy)
    (h : .lexical (.direct w,p) ∈ grammar.outputs q) :
    ∃ f, (⟨w,q.frame.focus⟩,f) ∈ q.register ∧
      ∀ b d (path : List Batch.B007.Modifier),
        Batch.B007.follow (UsageLimits.evaluate p b d) path = Batch.B007.follow f path := by
  obtain ⟨_,_,_,_,_,f,hf,e⟩ := (lexical_iff q _).mp h
  simp only [Prod.mk.injEq,UsageLimits.History.direct.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  apply UsageLimits.stableAgreement
    ⟨q.register,name q,.taddhitaLup,.lexical f⟩
  exact (UsageLimits.exactInherent.iff_spec _).mpr ⟨rfl,f,hf,fun _ _ => rfl⟩

/-! ## Witnesses at the interface of the two passes -/

private def sample (k : String) (slot : Fin 21) (p : Place) : Request where
  frame := ⟨⟨1,k,.sup slot⟩,2,[1,2],[(1,2)]⟩
  site := p
  citation := k

private def gravelName := sample "SarkarA" 2
  {ground := .present,classes := [.kumudaFirst,.varaha],pending := some "ṭhac"}

/-- Even a spurious pending ṭhac cannot replace the aṇ actually lost. -/
theorem six : grammar.outputs gravelName =
    [.provisional (.lup "aṇ"),.provisional (.add "aṇ"),
     .provisional (.add "ṭhac"),.provisional (.add "kak"),
     .provisional (.add "ṭhak"),.provisional (.add "cha")] := by decide

private def men : Features := ⟨.masculine,.plural⟩

private def district : Request :=
  {sample "paYcAla" 17 {ground := .resident,feature := .janapada,names := ["paYcAla"]}
    with register := [(⟨"paYcAla",2⟩,men)]}

example : choices district = [.lup "aṇ"] ∧
    grammar.outputs district = [.lexical (.direct "paYcAla",.lexical men)] := by decide

-- Even a different communicated motivation blocks direct reanalysis.
example : grammar.outputs {district with conveyed := [.madeBy (.plain "x".toList)]} =
    [.provisional (.lup "aṇ")] := by decide

-- The right string paired with a different referent is insufficient.
example : grammar.outputs {district with register := [(⟨"paYcAla",3⟩,men)]} =
    [.provisional (.lup "aṇ")] := by decide

example : grammar.outputs {district with citation := "pAYcAla",register := [(⟨"pAYcAla",2⟩,men)]} = [.provisional (.lup "aṇ")] := by decide

example : grammar.outputs (sample "udumbara" 2
    {ground := .present,feature := .janapada,names := ["Odumbara"]}) =
    [.provisional (.add "aṇ")] := by decide

-- An ordinary final-u source may hide añ rather than aṇ.
example : grammar.outputs (sample "kuru" 17
    {ground := .resident,feature := .janapada,names := ["kuru"]}) =
    [.provisional (.lup "añ")] := by decide

private def shirisha : Request :=
  {sample "SirIza" 17 {ground := .nearby,classes := [.arihana,.kumudaFirst,.varaha,.varana]}
    with register := [(⟨"SirIza",2⟩,men)]}

-- Śirīṣa retains its overt gaṇa affixes when the ordinary stream is reviewed.
example : grammar.outputs shirisha =
    [.lexical (.direct "SirIza",.lexical men),.provisional (.add "vuñ"),
     .provisional (.add "ṭhac"),.provisional (.add "kak")] := by decide

example : grammar.outputs (sample "ajakaroRI" 6
    {ground := .agent,feature := .well,finalMember := some "roRI"}) =
    [.provisional (.add "aṇ")] := by decide

example : grammar.outputs (sample "kfkavAku" 6 {ground := .agent}) =
    [.provisional (.add "aṇ")] := by decide

example : grammar.outputs (sample "kakanda" 6
    {ground := .agent,feminine := true,region := .east}) =
    [.provisional (.add "añ")] := by decide

example : grammar.outputs (sample "saNkala" 6
    {ground := .agent,classes := [.sankala]}) =
    [.provisional (.add "añ")] := by decide

example : grammar.outputs (sample "suvAstu" 15
    {ground := .nearby,feature := .river,classes := [.suvastu]}) =
    [.provisional (.add "aṇ")] := by decide

example : grammar.outputs (sample "ikzu" 2
    {ground := .present,feature := .river,matupStem := some "ikzumatI",names := ["ikzumatI"]}) =
    [.provisional (.add "matup")] := by decide

example : grammar.outputs (sample "BagIraTa" 6
    {ground := .agent,feature := .river,matupStem := some "BagIraTavatI",names := ["BAgIraTI"]}) =
    [] := by decide

example : grammar.outputs (sample "naqa" 2 {ground := .present,classes := [.trna]}) =
    [.provisional (.add "sa"),.provisional (.add "ḍmatup"),
     .provisional (.add "ḍvalac"),.provisional (.kuk "naqak" "cha")] := by decide

example : grammar.outputs (sample "takzan" 6 {ground := .agent}) =
    [.provisional (.kuk "takzak" "cha")] := by decide

-- Wrong case, missing dependency and absence of naming intent all stop
-- the derivation before an otherwise eligible lexical alternative.
example : grammar.outputs (sample "SarkarA" 6 gravelName.site) = [] ∧
    grammar.outputs {gravelName with frame := {gravelName.frame with dependencies := []}} = [] ∧
    grammar.outputs {gravelName with site := {gravelName.site with proper := false}} = [] := by
  decide

end Panini.Whole.SchoolPlace
