import Panini.Whole.TimeRegion
import Panini.Certified.RegionalNames

/-!
# Half, middle and island at the śaiṣika attachment site

This extends TimeRegion's proposal pass on its own request and packet
types. One analyzed frame supplies the actual occurrence, dependency,
case and meaning. Its time and personal readings still go through
TimeRegion. On the new non-temporal nominal branch we assume upstream
IAST lexeme and immediate compound analysis, directional meaning of the
first member, denotation of the whole, the intended derivative sense,
the waters near the island and the derivative's referent. A simple dvīpa
here denotes a place. The spelling of a compound is supplied, not
computed from the constituents. In particular the cited first member
need not occur literally in the compounded word.

Kāśikā, Puṣpā text, 4.3.4–10
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.10.htm
At 7 the geographic pair displaces the directional pair, including
the loss of yat. As in RegionalDerivation, 5 precedes 6. We leave the
intersection of 5 and 7 outside the domain. We omit the vārttika on
other compounds and additions to 8. At 9 just measure characterizes
the intended derivative, independently of the frame's case relation.
For 10 we recover the competing island grants from 4.2.133–134
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
As in TimeRegion this is the inherited proposal stage, before later
sense-specific replacements, accent, strengthening and inflection.
-/

namespace Panini.Whole.MiddleRegion

open Certified.OriginSense
open Certified.RegionalDerivation (Half Division Specified special bare four compass
  geographic unqualified fourSpec compassSpec geographicSpec HasFirst
  exactHalf exactFour exactCompass exactGeographic)
open Certified

structure Input extends TimeRegion.Request where
  members : Option (String × String) := none
  directional : Bool := false
  division : Division := .other
  usage : MiddleUse := .other
  waters : List Water := []
  referent : RegionalNames.Target := .other

/-- Eligibility uses only the analysis, before considering any output. -/
def Scope (x : Input) : Prop :=
  match x.members with
  | none => x.frame.stem = "ardha" ∨ x.frame.stem = "madhya" ∨ x.frame.stem = "dvīpa"
  | some (s,t) => t = "ardha" ∧
      ((Specified s ∧ (¬ x.directional ∨ x.division = .other)) ∨
       (¬ Specified s ∧ x.directional))

def Domain (x : Input) : Prop :=
  Residual x.frame ∧ ¬ Temporal x.frame ∧ ¬ TimeRegion.Personal x.frame ∧
    ¬ x.frame.indecl ∧ Scope x

def inScope (x : Input) : Bool :=
  match x.members with
  | none => ["ardha","madhya","dvīpa"].contains x.frame.stem
  | some (s,t) => t == "ardha" &&
      if special s then !x.directional || x.division == .other else x.directional

def enabled (x : Input) : Bool :=
  active x.frame && !temporal x.frame &&
    !["yuṣmad","asmad"].contains x.frame.stem && !x.frame.indecl && inScope x

theorem scope_iff (x : Input) : inScope x = true ↔ Scope x := by
  cases h : x.members with
  | none => simp [inScope, Scope, h]
  | some p =>
    rcases p with ⟨s,t⟩
    have e : special s = true ↔ Specified s := by simp [special, Specified]
    by_cases k : Specified s <;>
      simp [inScope, Scope, h, e, k, ← Bool.not_eq_true]

theorem enabled_iff (x : Input) : enabled x = true ↔ Domain x := by
  simp [enabled, Domain, active_iff, scope_iff, ← Bool.not_eq_true, temporal_iff,
    TimeRegion.Personal, and_assoc]

/-- A direct output condition. There is no appeal to a search, a
winning rule number or the presence or absence of some other output. -/
def Affix (x : Input) (a : Action) : Prop :=
  let f := x.frame
  match x.members with
  | none =>
      (f.stem = "ardha" ∧ a = plain f .yat) ∨
      (f.stem = "madhya" ∧
        ((x.usage = .justMeasure ∧ a = plain f .plainA) ∨
         (x.usage ≠ .justMeasure ∧ a = plain f .ma))) ∨
      (f.stem = "dvīpa" ∧
        ((Water.sea ∈ x.waters ∧ a = plain f .«yañ») ∨
         (Water.sea ∉ x.waters ∧
          ((RegionalNames.Personal x.referent ∧ a = plain f .«vuñ») ∨
           (¬ RegionalNames.Personal x.referent ∧ a = plain f .«aṇ»)))))
  | some (s,_) =>
      (Specified s ∧ a = plain f .yat) ∨
      (¬ Specified s ∧
        ((x.division = .other ∧ a = plain f .yat) ∨
         (x.division ≠ .other ∧ a = plain f .«añ») ∨
         a = plain f .«ṭhañ»))

def half (x : Input) (a : Action) : Half :=
  ⟨⟨x.frame,a⟩,x.members,x.directional,x.division⟩

def simple (x : Input) : List Action :=
  let f := x.frame
  [plain f .yat, plain f .ma, plain f .plainA].filter fun a =>
    bare (half x a) || middle false ⟨⟨f,a⟩,x.usage⟩ || middle true ⟨⟨f,a⟩,x.usage⟩

def parts (x : Input) : List Action :=
  let f := x.frame
  TimeRegion.prefer
    ([plain f .«añ»,plain f .«ṭhañ»].filter fun a => geographic (half x a))
    ([plain f .yat,plain f .«ṭhañ»].filter fun a =>
      four (half x a) || compass (half x a))

/-- This conversion is used only at the exact IAST key dvīpa. The SLP1
query keeps the very same source and every field read by dispatch. -/
def islandQuery (x : Input) (suffix : String) : RegionalNames.Query :=
  ⟨{x.frame with stem := "dvIpa"}, {locality := .other, target := x.referent},
    (x.frame.source, "dvIpa", .grant suffix)⟩

def islandOffers (x : Input) : List Action :=
  let f := x.frame
  TimeRegion.prefer
    (if island ⟨⟨f,plain f .«yañ»⟩,x.waters⟩ then [plain f .«yañ»] else [])
    (TimeRegion.prefer
      (if RegionalNames.choose RegionalNames.people (islandQuery x "vuñ")
       then [plain f .«vuñ»] else [])
      (if RegionalNames.choose RegionalNames.kaccha (islandQuery x "aṇ")
       then [plain f .«aṇ»] else []))

def options (x : Input) : List Action :=
  if x.members = none then
    if x.frame.stem = "dvīpa" then islandOffers x else simple x
  else parts x

private theorem converted (x : Input) (h : Residual x.frame) :
    Residual {x.frame with stem := "dvIpa"} := by
  obtain ⟨r,k,e,u⟩ := h
  refine ⟨r,k,e,?_⟩
  cases k <;> exact u

private theorem earlier (x : Input) (h : Residual x.frame) :
    RegionalNames.choose RegionalNames.kaccha (islandQuery x "aṇ") = true ∧
    (RegionalNames.choose RegionalNames.people (islandQuery x "vuñ") = true ↔
      RegionalNames.Personal x.referent) := by
  rw [RegionalNames.exactKaccha.iff_spec, RegionalNames.exactPeople.iff_spec]
  simp [RegionalNames.Accepts, RegionalNames.Law, islandQuery, converted x h,
    RegionalNames.Regional, RegionalNames.Place]

-- connects: Panini.Certified.RegionalNames | Panini.Certified.OriginSense | island_winner | Recover both Kacchādi grounds for dvīpa at the original site and displace even a human vuñ at sea.
theorem island_winner (x : Input) (h : Residual x.frame) (w : x.frame.stem = "dvīpa") :
    (Water.sea ∈ x.waters → islandOffers x = [plain x.frame .«yañ»]) ∧
    (Water.sea ∉ x.waters → RegionalNames.Personal x.referent →
      islandOffers x = [plain x.frame .«vuñ»]) ∧
    (Water.sea ∉ x.waters → ¬ RegionalNames.Personal x.referent →
      islandOffers x = [plain x.frame .«aṇ»]) := by
  obtain ⟨a,v⟩ := earlier x h
  have y : island ⟨⟨x.frame,plain x.frame .«yañ»⟩,x.waters⟩ = true ↔
      Water.sea ∈ x.waters := by
    rw [exactSea.iff_spec]
    simp [seaReading, Offer, h, w]
  refine ⟨fun s => ?_, fun s p => ?_, fun s p => ?_⟩
  · simp [islandOffers, TimeRegion.prefer, y, s]
  · simp [islandOffers, TimeRegion.prefer, y, s, v, p]
  · simp [islandOffers, TimeRegion.prefer, y, s, v, p, a]

/-- The second alternative is tested independently in each family.
The geographic test is performed for the full pair before any fallback. -/
theorem parts_winner (x : Input) (h : Residual x.frame) (s : String)
    (e : x.members = some (s,"ardha")) :
    (Specified s → (¬ x.directional ∨ x.division = .other) →
      parts x = [plain x.frame .yat]) ∧
    (¬ Specified s → x.directional →
      ((x.division = .other → parts x = [plain x.frame .yat,plain x.frame .«ṭhañ»]) ∧
       (x.division ≠ .other → parts x = [plain x.frame .«añ»,plain x.frame .«ṭhañ»]))) := by
  have d : (x.division = .villagePart ∨ x.division = .territoryPart) ↔
      x.division ≠ .other := by cases x.division <;> simp
  have g (a : Action) : geographic (half x a) = true ↔
      x.division ≠ .other ∧ x.directional ∧ Pair ⟨x.frame,a⟩ .«añ» .«ṭhañ» := by
    rw [exactGeographic.iff_spec]
    simp [geographicSpec, half, d, HasFirst, h, e]
  have b (a : Action) : (four (half x a) || compass (half x a)) = true ↔
      (Specified s ∧ Offer ⟨x.frame,a⟩ .yat) ∨
      (x.directional ∧ ¬ Specified s ∧ Pair ⟨x.frame,a⟩ .yat .«ṭhañ») := by
    rw [Bool.or_eq_true, exactFour.iff_spec, exactCompass.iff_spec]
    simp [fourSpec, compassSpec, HasFirst, half, h, e]
  constructor
  · rintro k (u | u) <;>
      simp [parts, TimeRegion.prefer, g, b, k, u, Pair, Offer, Retain, plain]
  · intro k t
    constructor <;> intro u <;>
      simp [parts, TimeRegion.prefer, g, b, k, t, u, Pair, Offer, Retain, plain]

private theorem simple_winner (x : Input) (h : Residual x.frame) (e : x.members = none) :
    (x.frame.stem = "ardha" → simple x = [plain x.frame .yat]) ∧
    (x.frame.stem = "madhya" →
      ((x.usage = .justMeasure → simple x = [plain x.frame .plainA]) ∧
       (x.usage ≠ .justMeasure → simple x = [plain x.frame .ma]))) := by
  refine ⟨fun w => ?_,fun w => ⟨fun k => ?_,fun k => ?_⟩⟩
  all_goals
    simp_all [simple, exactHalf.iff_spec, exactMiddle.iff_spec, exactMeasure.iff_spec,
      half, unqualified, middleReading, measureReading, Offer, Retain, plain]

/-- Nonempty means that a genuine suffix is available, independently
of the option of keeping the phrase. -/
def Menu (x : Input) (xs : List Action) : Prop :=
  xs ≠ [] ∧ xs.length ≤ 2 ∧ xs.Nodup ∧ ∀ a, a ∈ xs ↔ Affix x a

theorem exact_options (x : Input) (h : Domain x) : Menu x (options x) := by
  have r := h.1
  have k := h.2.2.2.2
  cases e : x.members with
  | none =>
    simp only [Scope,e] at k
    obtain ⟨y,m⟩ := simple_winner x r e
    rcases k with w|w|w
    · simp [Menu, options, Affix, e, w, y w]
    · by_cases j : x.usage = .justMeasure
      · simp [Menu, options, Affix, e, w, (m w).1 j, j]
      · simp [Menu, options, Affix, e, w, (m w).2 j, j]
    · obtain ⟨coast,person,other⟩ := island_winner x r w
      by_cases u : Water.sea ∈ x.waters
      · simp [Menu, options, Affix, e, w, coast u, u]
      by_cases p : RegionalNames.Personal x.referent
      · simp [Menu, options, Affix, e, w, person u p, u, p]
      · simp [Menu, options, Affix, e, w, other u p, u, p]
  | some z =>
    rcases z with ⟨s,t⟩
    simp only [Scope,e] at k
    obtain ⟨rfl,k⟩ := k
    obtain ⟨fourth,rest⟩ := parts_winner x r s e
    rcases k with ⟨p,u⟩|⟨p,d⟩
    · simp [Menu, options, Affix, e, fourth p u, p]
    · by_cases n : x.division = .other
      · simp [Menu, options, Affix, e, (rest p d).1 n, p, n, plain]
      · simp [Menu, options, Affix, e, (rest p d).2 n, p, n, plain]

def spatial (x : Input) : List Action :=
  if enabled x then .defer x.frame.order :: options x else []

def Spatial (x : Input) (a : Action) : Prop :=
  Domain x ∧ (a = .defer x.frame.order ∨ Affix x a)

theorem spatial_exact (x : Input) : TimeRegion.Enumerates (spatial x) (Spatial x) := by
  intro a
  by_cases h : Domain x
  · simp [spatial, Spatial, enabled_iff, h, (exact_options x h).2.2.2 a]
  · simp [spatial, Spatial, enabled_iff, h]

theorem disjoint (x : Input) (h : Domain x) : ¬ TimeRegion.Domain x.frame := by
  rintro ⟨_,⟨t,_⟩|⟨_,p⟩⟩
  · exact h.2.1 t
  · exact h.2.2.1 p

/-- Both sources of proposals use exactly the same occurrence, request,
trace and packet type. The appended branch cannot duplicate an old one. -/
def select : Pass Input Action TimeRegion.Packet where
  accepts x := TimeRegion.Domain x.frame ∨ Domain x
  allows x a p := (TimeRegion.Proposed x.frame a ∨ Spatial x a) ∧
    p = ⟨x.toRequest,a⟩
  run x := TimeRegion.select.run x.toRequest ++
    (spatial x).map fun a => (a,⟨x.toRequest,a⟩)
  checked := by
    intro x a p
    rw [List.mem_append, TimeRegion.select.checked, List.mem_map]
    change ((TimeRegion.Proposed x.frame a ∧ p = ⟨x.toRequest,a⟩) ∨ _) ↔ _
    constructor
    · rintro (⟨h,rfl⟩ | ⟨b,h,e⟩)
      · exact ⟨.inl h,rfl⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact ⟨.inr ((spatial_exact x b).mp h),rfl⟩
    · rintro ⟨h|h,rfl⟩
      · exact .inl ⟨h,rfl⟩
      · exact .inr ⟨a,(spatial_exact x a).mpr h,rfl⟩
  progress := by
    intro x
    constructor
    · rintro (h|h)
      · obtain ⟨a,k⟩ := List.exists_mem_of_ne_nil _ (TimeRegion.proposals_progress x.frame h)
        exact ⟨a,_,.inl ((TimeRegion.proposals_exact x.frame a).mp k),rfl⟩
      · obtain ⟨a,k⟩ := List.exists_mem_of_ne_nil _ (exact_options x h).1
        exact ⟨a,_,.inr ⟨h,.inr (((exact_options x h).2.2.2 a).mp k)⟩,rfl⟩
    · rintro ⟨a,p,h|h,_⟩
      · exact .inl h.1
      · exact .inr h.1

theorem feeds : select.Feeds TimeRegion.realize := fun _ _ _ _ => trivial

def grammar := select.chain TimeRegion.realize feeds

/-- Neither a retained expression nor a newly offered aṇ can trigger
a pronominal edit on this branch, regardless of the number of referents. -/
private theorem unchanged (q : TimeRegion.Request) (n : ¬ TimeRegion.Personal q.frame)
    (a : Action) : TimeRegion.realize.outputs ⟨q,a⟩ = [a] := by
  have empty : TimeRegion.edits ⟨q,a⟩ = [] := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨b,h⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨_,_,_,s,_⟩ := (TimeRegion.edits_exact _ b).mp h
    rcases s with ⟨_,_,_,c⟩|⟨_,_,_,c⟩ <;> exact n (c.imp And.left And.left)
  simp [Pass.outputs, TimeRegion.realize, TimeRegion.resolve, TimeRegion.prefer, empty]

private theorem unchanged_all (q : TimeRegion.Request) (n : ¬ TimeRegion.Personal q.frame)
    (xs : List Action) :
    (xs.map fun a => TimeRegion.Packet.mk q a).flatMap TimeRegion.realize.outputs = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, List.flatMap_cons, unchanged q n a, ih]
    rfl

-- connects: Panini.Whole.TimeRegion | Panini.Certified.RegionalDerivation | extension | Feed every new spatial proposal through the original replacement pass, preserving its marked site and all earlier outcomes in order.
theorem extension (x : Input) :
    grammar.outputs x = TimeRegion.grammar.outputs x.toRequest ++ spatial x := by
  rw [grammar, Pass.outputs_chain, TimeRegion.grammar, Pass.outputs_chain]
  have eq : select.outputs x = TimeRegion.select.outputs x.toRequest ++
      (spatial x).map (fun a => TimeRegion.Packet.mk x.toRequest a) := by
    simp [Pass.outputs, select, Function.comp_def]
  rw [eq, List.flatMap_append]
  by_cases h : Domain x
  · rw [unchanged_all x.toRequest h.2.2.1]
  · simp [spatial, enabled_iff, h]

-- connects: Panini.Certified.RegionalDerivation | Panini.Certified.OriginSense | complete | Recover all and only spatial, temporal and personal results from case, dependency, compound, denotation and reference evidence at one shared affix site.
theorem complete (x : Input) (a : Action) :
    a ∈ grammar.outputs x ↔ TimeRegion.Derives x.toRequest a ∨ Spatial x a := by
  rw [extension, List.mem_append, TimeRegion.complete, spatial_exact x a]

theorem productive (x : Input) :
    grammar.outputs x ≠ [] ↔ TimeRegion.Domain x.frame ∨ Domain x := by
  simp only [Pass.outputs, ne_eq, List.map_eq_nil_iff, ← Pass.productive]
  rfl

theorem spatial_results (x : Input) (h : Domain x) :
    grammar.outputs x = .defer x.frame.order :: options x := by
  have empty : TimeRegion.grammar.outputs x.toRequest = [] :=
    Classical.byContradiction fun k => disjoint x h ((TimeRegion.productive _).mp k)
  rw [extension, empty, List.nil_append, spatial, if_pos ((enabled_iff x).mpr h)]

/-- The new arm contributes at most two actual suffixes and retention.
Its searches are structural filters of fixed lists and membership checks
on finite input data. There are exactly two passes, with no fuel. -/
theorem bound (x : Input) :
    (grammar.outputs x).length ≤ 80 ∧
    (Domain x → 2 ≤ (grammar.outputs x).length ∧ (grammar.outputs x).length ≤ 3) := by
  by_cases h : Domain x
  · rw [spatial_results x h, List.length_cons]
    have n := (exact_options x h).2.1
    have k := List.length_pos_iff.mpr (exact_options x h).1
    omega
  · simp [extension, spatial, enabled_iff, h, TimeRegion.bound]

/-! Whole-list controls include the order of the paraphrase and the
identity of the occurrence on which a surviving suffix is attached. -/

private def base (w : String) : Input :=
  {frame := {stem := w, source := 7, order := [7,3,2], links := [(7,2)]}}

private def splitHalf (first stem : String) (d : Division) : Input :=
  {base stem with members := some (first,"ardha"), directional := true, division := d}

theorem half_controls :
    grammar.outputs (base "ardha") = [.defer [7,3,2],.attach 7 "ardha" [] .yat] ∧
    grammar.outputs (splitHalf "para" "parārdha" .other) =
      [.defer [7,3,2],.attach 7 "parārdha" [] .yat] ∧
    grammar.outputs (splitHalf "pūrva" "pūrvārdha" .other) =
      [.defer [7,3,2],.attach 7 "pūrvārdha" [] .yat,.attach 7 "pūrvārdha" [] .«ṭhañ»] ∧
    grammar.outputs (splitHalf "pūrva" "pūrvārdha" .villagePart) =
      [.defer [7,3,2],.attach 7 "pūrvārdha" [] .«añ»,.attach 7 "pūrvārdha" [] .«ṭhañ»] ∧
    grammar.outputs {splitHalf "pūrva" "pūrvārdha" .villagePart with directional := false} = [] ∧
    grammar.outputs (splitHalf "para" "parārdha" .territoryPart) = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem middle_controls :
    grammar.outputs {base "madhya" with usage := .position} =
      [.defer [7,3,2],.attach 7 "madhya" [] .ma] ∧
    grammar.outputs {base "madhya" with usage := .justMeasure} =
      [.defer [7,3,2],.attach 7 "madhya" [] .plainA] ∧
    grammar.outputs {base "madhya" with
      frame := {(base "madhya").frame with relation := .withinMeasure}, usage := .position} =
      [.defer [7,3,2],.attach 7 "madhya" [] .ma] ∧
    grammar.outputs {base "madhya" with frame := {(base "madhya").frame with role := .abl}} = [] :=
  ⟨rfl,rfl,rfl,rfl⟩

private def islandUse (t : RegionalNames.Target) (ws : List Water) : Input :=
  {base "dvīpa" with waters := ws, referent := t}

theorem island_controls :
    grammar.outputs (islandUse .person [.river,.sea]) =
      [.defer [7,3,2],.attach 7 "dvīpa" [] .«yañ»] ∧
    grammar.outputs (islandUse .other [.sea]) =
      [.defer [7,3,2],.attach 7 "dvīpa" [] .«yañ»] ∧
    grammar.outputs (islandUse .person [.river]) =
      [.defer [7,3,2],.attach 7 "dvīpa" [] .«vuñ»] ∧
    grammar.outputs (islandUse .other [.river]) =
      [.defer [7,3,2],.attach 7 "dvīpa" [] .«aṇ»] ∧
    grammar.outputs {islandUse .person [.sea] with
      frame := {(base "dvīpa").frame with links := [(2,7)]}} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.MiddleRegion
