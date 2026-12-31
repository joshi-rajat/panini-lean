import Panini.Whole.FirstTone
import Panini.Certified.FinalAccent

/-!
# Which instrumental compounds keep the first accent?

Kāśikā, Puṣpā text, 2.1.31 (third case with miśra, kalaha and ūnārtha)
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
and 6.2.2, 153–154 (explicit apavāda, guḍa, sam and the king)
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/

The commentary uses the exclusion of preverbs in 154 to show precisely
why the earlier compound licence includes prefixed miśra. We therefore
route the same overt lexeme with and without sam through 2.1.31. The
preverb contributes a real vowel even when it blocks the final accent.
The other blocker follows the first reading of sandhi, a common purpose
by pledge. Each record lists the occurrences representing parties to one
such agreement. Related parties on different records do not suffice.
For ūnārtha take vikala of a measured shortfall, with actual and required
quantities in the same unit. Take kalaha lexically. No literal artha.

FirstTone handles the 2.1.30 causal construction. We reuse its alignment
and instrumental pitch competition only, entering through different
formation evidence. PronounVeto uses 2.1.31 with pūrva for declension.
Here both branches of the optional formation survive. Only the joined
branch receives a compound pitch. No ellipsis of miśra, nañ, derivation
of lexical accents, recovery of meanings from strings, or claim about
the other heads, other accent rules or other formation routes.

Inputs supply linked semantic analyses, lexical vowel tiers and actual
suP indices before ordinary loss. Joined results give bare concatenated
IAST bases before sandhi (including sam before m), plus primary pitch
in vowel order. Free results are the two technical supports only, with
no treatment of external inflection, recitation or sentence accent.
-/

namespace Panini.Whole.MixedTone

open Batch Certified
open FirstAccent (Contour high AtEnd Preserved)
open FirstTone (Site)

inductive Head where
  | misra (sam : Bool)
  | vikala (actual required : Nat)
  | kalaha
  deriving DecidableEq

def Head.key : Head → String
  | .misra _ => "miśra"
  | .vikala .. => "vikala"
  | .kalaha => "kalaha"

def Head.prefixes : Head → List String
  | .misra true => ["sam"]
  | _ => []

section Phones
open Sound
local instance : Coe Sound B163.Phone := ⟨B163.Phone.listed⟩

def Head.phones : Head → B163.Stem
  | .misra pre =>
    (if pre then [s,a,m] else [] : B163.Stem) ++ ([m,i,«ś»,r,a] : B163.Stem)
  | .vikala .. => [v,i,k,a,l,a]
  | .kalaha => [k,a,l,a,h,a]
end Phones

theorem overt (w : Head) :
    Integration.Nasal.spell w.phones = String.join w.prefixes ++ w.key := by
  rcases w with (_|_) | ⟨_,_⟩ | _ <;> rfl

structure Input where
  first : FirstTone.Member
  secondId : Nat
  head : Head
  ending : B018.Sup
  tones : Contour
  links : B018.Dependencies
  pacts : List (List Nat) := []

def second (x : Input) : FirstTone.Member :=
  { id := x.secondId, stem := x.head.phones, sup := x.ending, tones := x.tones }

def view (x : Input) : FirstTone.Input := {a := x.first, b := second x}

def analysis (x : Input) : CompoundClass.Analysis :=
  { x := x.first.word, y := ⟨x.secondId,x.head.key,.sup x.ending⟩, links := x.links
    right := match x.head with
      | .vikala actual required => if actual < required then [.deficiency] else []
      | _ => [] }

def form (x : Input) (joined : Bool) : CompoundClass.Result :=
  if joined then .joined .tatpurusa (analysis x).x (analysis x).y
  else .free (analysis x).x (analysis x).y

def license (x : Input) (joined : Bool) : Bool :=
  FirstTone.aligned x.first && FirstTone.aligned (second x) &&
    CompoundClass.run .freeTat CompoundClass.comparison ⟨analysis x,form x joined⟩

def Meaning : Head → Prop
  | .vikala actual required => actual < required
  | _ => True

def Eligible (x : Input) :=
  FirstTone.Ready (view x) ∧ x.first.id ≠ x.secondId ∧
    ((x.secondId,x.first.id) ∈ x.links ∨ (x.first.id,x.secondId) ∈ x.links) ∧
    CompoundClass.triplet x.first.word 2 ∧ Meaning x.head

theorem license_iff (x : Input) (j : Bool) : license x j = true ↔ Eligible x := by
  have semantic : CompoundClass.comparisonSpec (analysis x) ↔
      CompoundClass.triplet x.first.word 2 ∧ Meaning x.head := by
    cases e : x.head with
    | vikala a b =>
      by_cases h : a < b <;> simp [CompoundClass.comparisonSpec,analysis,e,Head.key,Meaning,h]
    | _ => simp [CompoundClass.comparisonSpec,analysis,e,Head.key,Meaning]
  rw [license,Bool.and_eq_true,Bool.and_eq_true,FirstTone.aligned_iff,
    FirstTone.aligned_iff,CompoundClass.exactComparison.iff_spec,CompoundClass.spec,semantic]
  cases j <;> simp [CompoundClass.supported,CompoundClass.outcome,form,Eligible,
    FirstTone.Ready,view,analysis,FirstTone.Member.word,and_assoc]

/-! The right lexical key has the same analysis in the two tests.
The number of slots always comes from the complete overt members. -/

def compact (x : Input) :=
  x.pacts.any fun p => p.contains x.first.id && p.contains x.secondId

def Compact (x : Input) :=
  ∃ p ∈ x.pacts, x.first.id ∈ p ∧ x.secondId ∈ p

theorem compact_iff (x : Input) : compact x = true ↔ Compact x := by
  simp [compact,Compact,List.any_eq_true]

def pitch : Option B134.Pitch → FinalAccent.Pitch
  | none => .low
  | some .udatta => .high
  | some .svarita => .svarita

def unpitch : FinalAccent.Pitch → Option B134.Pitch
  | .low => none
  | .high => high
  | .svarita => some .svarita

def slots (key : String) (ts : Contour) : FinalAccent.Member :=
  ⟨key,{lexical := pitch (ts.headD none)},ts.tail.map fun t => {lexical := pitch t}⟩

def frame (x : Input) : FinalAccent.Frame :=
  { left := slots x.first.key x.first.tones
    right := slots (analysis x).y.stem (second x).tones
    kind := .tatpurusa
    sourceCase := if CompoundClass.hasRow (analysis x).x 2 then .instrumental else .other
    rightSense := if (analysis x).right.contains .deficiency then .deficiency else .other
    rightPreverbs := x.head.prefixes
    compact := compact x }

def trial (x : Input) : FinalAccent.Query :=
  ⟨frame x,FinalAccent.score (frame x) .rightLast⟩

def shift (x : Input) :=
  FinalAccent.run .rightLast FinalAccent.lack (trial x) ||
  FinalAccent.run .rightLast FinalAccent.mixed (trial x)

def Special (x : Input) : Prop :=
  match x.head with
  | .misra pre => pre = false ∧ ¬ Compact x
  | .vikala a b => a < b
  | .kalaha => True

private theorem pattern (x : Input) :
    FinalAccent.Pattern .rightLast (trial x).b (trial x).tones :=
  (FinalAccent.pattern_iff ..).mpr rfl

theorem shift_iff (x : Input) (h : Eligible x) : shift x = true ↔ Special x := by
  have ins := (CompoundClass.row_iff x.first.word 2).mpr h.2.2.2.1
  have pact : compact x = false ↔ ¬ Compact x := by
    rw [← compact_iff]
    cases compact x <;> decide
  rw [shift,Bool.or_eq_true,FinalAccent.exactLack.iff_spec,FinalAccent.exactMixed.iff_spec]
  simp only [FinalAccent.Assign,pattern,and_true]
  cases e : x.head with
  | vikala a b =>
    by_cases hab : a < b <;>
      simp [Special,trial,frame,analysis,ins,slots,e,Head.key,Head.prefixes,hab]
  | misra pre =>
    cases pre <;> simp [Special,trial,frame,analysis,ins,slots,e,Head.key,Head.prefixes,pact]
  | kalaha => simp [Special,trial,frame,analysis,ins,slots,e,Head.key,Head.prefixes]

def raised (x : Input) : Contour := (trial x).tones.map unpitch

private theorem low_slots (xs : List FinalAccent.Slot) :
    (FinalAccent.mute xs).map unpitch = List.replicate xs.length none := by
  induction xs with
  | nil => rfl
  | cons a ts ih =>
    rw [List.length_cons,List.replicate_succ,← ih]
    rfl

-- connects: Panini.Certified.FinalAccent | Panini.Whole.FirstTone | shared_tier | The exception and the ordinary final proposal address the same slots, including a preverb vowel.
theorem shared_tier (x : Input) (h : FirstTone.Ready (view x)) :
    raised x = FirstTone.normal (view x) := by
  have hl : x.first.tones.length = x.first.count := h.1.2.1
  have hr : (second x).tones.length = (second x).count := h.2.2.1
  have lp : 0 < x.first.count := h.1.1
  have rp : 0 < (second x).count := h.2.1
  have len : ((frame x).left.all ++ (frame x).right.rest).length =
      FirstTone.total (view x) - 1 := by
    rw [FirstTone.total_count]
    simp only [List.length_append,FinalAccent.Member.all,List.length_cons,frame,
      slots,List.length_map,List.length_tail,hl,hr,view]
    omega
  simp only [raised,trial,FinalAccent.score,List.map_append,low_slots,len,
    List.map_cons,List.map_nil,unpitch,FirstTone.normal]

def winner (x : Input) : Site × Contour :=
  if shift x then (.last,raised x) else FirstTone.winner (view x) .instrumental

def Marked (x : Input) : Prop := ∃ p : B134.Pitch, some p ∈ x.first.tones

def PitchSpec (x : Input) (site : Site) (z : Contour) : Prop :=
  match site with
  | .first => ¬ Special x ∧ Marked x ∧ Preserved x.first.tones (second x).count z
  | .last => (Special x ∨ ¬ Marked x) ∧ AtEnd x.first.tones (second x).count z

-- connects: Panini.Whole.FirstTone | Panini.Certified.FinalAccent | winner_iff | Resolve the marked instrumental peak against actual deficiency, kalaha and unprefixed non-compact miśra.
theorem winner_iff (x : Input) (h : Eligible x) (s : Site) (z : Contour) :
    winner x = (s,z) ↔ PitchSpec x s z := by
  unfold winner
  by_cases e : Special x
  · rw [if_pos ((shift_iff x h).mpr e), shared_tier x h.1]
    have last : AtEnd x.first.tones (second x).count z ↔ z = FirstTone.normal (view x) :=
      FirstTone.last_iff (view x) h.1 z
    cases s <;> simp [PitchSpec,e,last,eq_comm]
  · rw [if_neg (mt (shift_iff x h).mp e), FirstTone.winner_iff _ h.1]
    cases s <;> simp [FirstTone.Result,FirstTone.ExceptionApplies,FirstTone.Ground,
      view,PitchSpec,Marked,e]

/-- Every actual override of an accented instrumental is audible on
the primary tier, independent of where the lexical mark was placed. -/
-- connects: Panini.Whole.FirstTone | Panini.Certified.FinalAccent | displaces | The final prescription strictly changes the successful first-member proposal.
theorem displaces (x : Input) (h : Eligible x) (m : Marked x) (e : Special x) :
    (FirstTone.winner (view x) .instrumental).1 = .first ∧
    (winner x).1 = .last ∧
    (FirstTone.winner (view x) .instrumental).2 ≠ (winner x).2 := by
  have prior : FirstTone.winner (view x) .instrumental = (.first,FirstTone.saved (view x)) :=
    (FirstTone.winner_iff _ h.1 _ _ _).mpr
      ⟨⟨trivial,m⟩,(FirstTone.saved_iff _ _).mpr rfl⟩
  rw [prior,winner,if_pos ((shift_iff x h).mpr e),shared_tier x h.1]
  refine ⟨rfl,rfl,fun eq => ?_⟩
  exact FirstAccent.distinct_sites _ _ _ h.1.2.1
    ((FirstTone.saved_iff (view x) _).mpr rfl) ((FirstTone.last_iff _ h.1 _).mpr eq)

inductive Output where
  | compound (base : String) (z : Contour)
  | separate (a b : B018.Word)
  deriving DecidableEq

def run (x : Input) : List (Option Site × Output) :=
  (if license x true then
    [(some (winner x).1,.compound (x.first.key ++ (second x).key) (winner x).2)] else []) ++
  (if license x false then [(none,.separate x.first.word (second x).word)] else [])

def Allows (x : Input) (s : Option Site) (o : Output) : Prop :=
  Eligible x ∧ match s,o with
    | some k,.compound b z =>
      b = x.first.key ++ (String.join x.head.prefixes ++ x.head.key) ∧ PitchSpec x k z
    | none,.separate a b => a = x.first.word ∧ b = (second x).word
    | _,_ => False

private theorem spelling (x : Input) :
    (second x).key = String.join x.head.prefixes ++ x.head.key := overt x.head

-- connects: Panini.Certified.CompoundClass | Panini.Certified.FinalAccent | exact_run | Both formation choices survive, only the joined one admits a 153 or 154 override.
theorem exact_run (x : Input) (s : Option Site) (o : Output) :
    (s,o) ∈ run x ↔ Allows x s o := by
  by_cases h : Eligible x
  · rw [run,if_pos ((license_iff x true).mpr h),if_pos ((license_iff x false).mpr h)]
    cases s with
    | none => cases o <;> simp [Allows,h]
    | some k =>
      cases o with
      | separate => simp [Allows,h]
      | compound b z =>
        rw [Allows,and_iff_right h]
        simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
          Prod.mk.injEq,Option.some.injEq,Output.compound.injEq,
          spelling,← winner_iff x h]
        simp [Prod.ext_iff,and_assoc,and_left_comm,and_comm,eq_comm]
  · simp [run,license_iff,Allows,h]

def derive : Pass Input (Option Site) Output where
  accepts := Eligible
  allows := Allows
  run := run
  checked := exact_run
  progress := by
    intro x
    exact ⟨fun h => ⟨none,.separate x.first.word (second x).word,h,rfl,rfl⟩,
      fun ⟨_,_,h,_⟩ => h⟩

def Derives (x : Input) (o : Output) : Prop := Eligible x ∧
  match o with
  | .separate a b => a = x.first.word ∧ b = (second x).word
  | .compound b z =>
    b = x.first.key ++ (String.join x.head.prefixes ++ x.head.key) ∧
      ((¬ Special x ∧ Marked x ∧ Preserved x.first.tones (second x).count z) ∨
       ((Special x ∨ ¬ Marked x) ∧ AtEnd x.first.tones (second x).count z))

-- connects: Panini.Certified.CompoundClass | Panini.Whole.FirstTone | complete | Determine all overt stems and contours or separate supports from original suP, links and meanings.
theorem complete (x : Input) (o : Output) : o ∈ derive.outputs x ↔ Derives x o := by
  rw [Pass.realizes]
  change (∃ s, Allows x s o) ↔ _
  cases o with
  | separate a b =>
    exact ⟨by rintro ⟨s,h,p⟩; cases s <;> simp_all [Derives],
      fun ⟨h,p⟩ => ⟨none,h,p⟩⟩
  | compound b z =>
    constructor
    · rintro ⟨_|(_|_),h,p⟩
      · contradiction
      · exact ⟨h,p.1,.inl p.2⟩
      · exact ⟨h,p.1,.inr p.2⟩
    · rintro ⟨h,p,k|k⟩
      · exact ⟨some .first,h,p,k⟩
      · exact ⟨some .last,h,p,k⟩

/-- Every admitted request yields its *compound* as well as the free
alternative. Traversals of links, pacts, spellings and pitches are finite.
Two formation probes, two exceptions and at most one ordinary competition
are followed by no further search. -/
theorem progress (x : Input) (h : Eligible x) :
    derive.outputs x =
      [.compound (x.first.key ++ (second x).key) (winner x).2,
       .separate x.first.word (second x).word] := by
  change (run x).map Prod.snd = _
  rw [run,if_pos ((license_iff _ _).mpr h),if_pos ((license_iff _ _).mpr h)]
  rfl

theorem bound (x : Input) :
    (derive.outputs x).length = if license x true then 2 else 0 := by
  by_cases h : Eligible x
  · rw [progress x h,if_pos ((license_iff _ _).mpr h)]
    rfl
  · change ((run x).map Prod.snd).length = _
    simp [run,license_iff,h]

/-- On a marked left member, retaining its pitch is possible exactly
in the two blocking environments. A surviving last peak cannot be a
different encoding of the preserved contour. -/
theorem retained_iff {x : Input} {b : String} {z : Contour}
    (h : .compound b z ∈ derive.outputs x) (m : Marked x) :
    Preserved x.first.tones (second x).count z ↔
      x.head = .misra true ∨ (x.head = .misra false ∧ Compact x) := by
  obtain ⟨g,_,p⟩ := (complete _ _).mp h
  have block : ¬ Special x ↔
      x.head = .misra true ∨ (x.head = .misra false ∧ Compact x) := by
    have a := g.2.2.2.2
    cases e : x.head with
    | misra pre => cases pre <;> simp [Special,e]
    | _ => simp_all [Special,Meaning]
  rw [← block]
  rcases p with ⟨n,_,q⟩ | ⟨k,q⟩
  · exact iff_of_true q n
  · exact iff_of_false (fun v => FirstAccent.distinct_sites _ _ _ g.1.2.1 v q)
      (fun n => k.elim n (fun nm => nm m))

section Examples
open Sound
local instance : Coe Sound B163.Phone := ⟨B163.Phone.listed⟩

private def cane : Input :=
  { first := {id := 1, stem := [g,u,«ḍ»,a], sup := 6, tones := [none,high]}
    secondId := 2, head := .misra false, ending := 2, tones := [high,none], links := [(2,1)] }

private def prefixed : Input :=
  { cane with head := .misra true, tones := [high,none,none] }

private def king : Input :=
  { cane with
    first := {id := 1, stem := [b,r,.aa,h,m,a,«ṇ»,a], sup := 8, tones := [none,none,high]}
    ending := 0, pacts := [[1,2]] }

private def short : Input :=
  { cane with
    first := {cane.first with stem := [m,.aa,«ṣ»,a]}
    head := .vikala 9 10, ending := 0, tones := [high,none,none] }

private def dispute : Input :=
  { short with first := {short.first with stem := [a,s,i]}, head := .kalaha }

/-- The attested contrasts are on the bare primary tier. Splitting
the pledge below is a constructed control on the same lexical input. -/
theorem contrasts :
    (derive.outputs cane).head? = some (.compound "guḍamiśra" [none,none,none,high]) ∧
    (derive.outputs prefixed).head? = some (.compound "guḍasammiśra" [none,high,none,none,none]) ∧
    (derive.outputs king).head? = some (.compound "brāhmaṇamiśra" [none,none,high,none,none]) ∧
    (derive.outputs {king with pacts := [[1,3],[2,3]]}).head? =
      some (.compound "brāhmaṇamiśra" [none,none,none,none,high]) ∧
    (derive.outputs short).head? = some (.compound "māṣavikala" [none,none,none,none,high]) ∧
    (derive.outputs dispute).head? = some (.compound "asikalaha" [none,none,none,none,high]) := by
  decide

theorem controls :
    derive.outputs {short with head := .vikala 10 10} = [] ∧
    derive.outputs {prefixed with tones := cane.tones} = [] ∧
    derive.outputs {king with first := {king.first with sup := 15}} = [] ∧
    derive.outputs {cane with links := []} = [] ∧
    derive.outputs {dispute with secondId := 1, links := [(1,1)]} = [] := by
  decide

end Examples
end Panini.Whole.MixedTone
