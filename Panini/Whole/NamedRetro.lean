import Panini.Whole.Attachment
import Panini.Certified.SibilantCases

/-!
# The two possible sounds between the stem vowel and locative plural s

The input is an analysed ordinary nominal contact at the start of 8.3.16.
It supplies the preceding sounds, the already established origin of final
r (ru on -as, -is, -us or original r after ī or ū), an assigned case,
an ordinary cardinal count and continuity. The edge of the stem is a pada
edge. The regular non-elided citation sup has audible su after loss of p.
We recover the citation from the case and count and retain it through the
contact. In particular nominative singular su cannot supply this suffix.

Kāśikā and Nyāsa at 8.3.16 contrast payaḥsu, sarpiḥṣu and gīrṣu.
The two alternatives of 8.3.36 feed the single-intervener reading of
8.3.58. For havis and yajus the commentary gives both paths. In the
sibilant branch this pass stops at sṣ, before the earlier s assimilates
to the new ṣ. The target here is the nonfinal s *of the ending*.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.36.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.58.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.59.htm

The arbitrary left context is carried through unchanged. We do not infer
lexical status, derive ru or vowel length, perform it deletion, or handle
num, compounds, root substitutions, later assimilation or doubling.
The separate test on arbitrary windows below also detects piled gaps.
-/

namespace Panini.Whole.NamedRetro

open Batch Certified
open Retroflexion (Letter lit Governs)

inductive Rim where
  | shortA | shortI | shortU | longIr | longUr
  deriving DecidableEq

def Rim.vowel : Rim → Letter
  | .shortA => lit .a
  | .shortI => lit .i
  | .shortU => lit .u
  | .longIr => .simple .ii
  | .longUr => .simple .uu

def Rim.fromRu : Rim → Bool
  | .longIr | .longUr => false
  | _ => true

structure Request where
  left : List Letter
  rim : Rim
  cas : B063.Case
  count : Nat
  continuous : Bool := true

def Domain (x : Request) :=
  x.continuous = true ∧ x.cas = .loc ∧ 3 ≤ x.count

instance (x : Request) : Decidable (Domain x) := by
  unfold Domain
  infer_instance

def citation (x : Request) :=
  (Integration.NumberCase.number? x.count).map fun n =>
    Nominal.notationOf (Nominal.recorded x.cas n)

theorem citation_iff (x : Request) :
    citation x = some "sup" ↔ x.cas = .loc ∧ 3 ≤ x.count := by
  have key (c : B063.Case) (n : B063.Count) :
      Nominal.notationOf (Nominal.recorded c n) = "sup" ↔ c = .loc ∧ n = .pl := by
    rw [(Nominal.recitations c n).2.1]
    cases c <;> cases n <;> decide
  have hc : Integration.NumberCase.number? x.count = some .pl ↔ 3 ≤ x.count :=
    Nominal.column _ _
  rw [← hc]
  unfold citation
  cases Integration.NumberCase.number? x.count <;> simp [key]

inductive Edge where
  | breath | dental | rhotic
  deriving DecidableEq

def Edge.early : Edge → Sibilants.Letter
  | .breath => .visarga
  | .dental => Sibilants.lit .s
  | .rhotic => Sibilants.lit .r

def Edge.late : Edge → Letter
  | .breath => .visarga
  | .dental => lit .s
  | .rhotic => lit .r

def junction (a b : Edge) (linked : Bool) : Sibilants.Contact :=
  { Sibilants.propose a.early (Sibilants.lit .s) b.early with
    connected := linked, startPada := false, after := some (Sibilants.lit .u) }

def offer (x : Request) (e : Edge) :=
  Sibilants.locative
    { c := junction .rhotic e x.continuous, sourceRu := x.rim.fromRu,
      next := if citation x == some "sup" then .locPlural else .other }

-- connects: Panini.Whole.Attachment | Panini.Certified.Sibilants | offer_iff | Restrict the origin-sensitive visarga change to the actual plural locative citation.
theorem offer_iff (x : Request) (e : Edge) :
    offer x e = true ↔ Domain x ∧
      ((x.rim.fromRu = true ∧ e = .breath) ∨ (x.rim.fromRu = false ∧ e = .rhotic)) := by
  unfold offer
  rw [Sibilants.exactLocative.iff_spec]
  have h (b : Bool) : (if b then Sibilants.Following.locPlural else .other) =
      .locPlural ↔ b = true := by cases b <;> decide
  cases e <;>
    simp [Sibilants.LocativeSpec, Sibilants.Same, Sibilants.Output, junction,
      Sibilants.propose, Edge.early, Sibilants.lit, h, citation_iff, Domain, and_assoc]

/-- Only an actual visarga reaches the optional operation. The other
surviving edge is the unchanged r of gīr, dhūr. -/
def expand (e : Edge) : List Edge :=
  if e == .breath then
    [Edge.breath,.dental].filter fun z => Sibilants.hiss (junction e z true)
  else [e]

theorem both : expand .breath = [.breath,.dental] := by
  have valid : Sibilants.Shar (Sibilants.lit .s) :=
    (Sibilants.shar_iff _).mp (by decide)
  simp [expand, Sibilants.exactHiss.iff_spec, Sibilants.HissSpec, Sibilants.FromH,
    junction, Sibilants.propose, Sibilants.Same, Sibilants.Output, Edge.early, valid]

def paths (x : Request) :=
  ([Edge.breath,.rhotic].filter (offer x)).flatMap expand

def options : Rim → List Edge
  | .longIr | .longUr => [.rhotic]
  | _ => [.breath,.dental]

theorem paths_eq (x : Request) :
    paths x = if Domain x then options x.rim else [] := by
  have hr : expand .rhotic = [.rhotic] := rfl
  by_cases h : Domain x <;> cases he : x.rim <;>
    simp [paths, offer_iff, he, h, Rim.fromRu, options, both, hr]

/-- Independent spelling alternatives by the history of the stem.
No pattern match on a proposed output is used to issue the ending. -/
def Permitted (r : Rim) (e : Edge) :=
  ((r = .shortA ∨ r = .shortI ∨ r = .shortU) ∧ (e = .breath ∨ e = .dental)) ∨
  ((r = .longIr ∨ r = .longUr) ∧ e = .rhotic)

theorem options_iff (r : Rim) (e : Edge) : e ∈ options r ↔ Permitted r e := by
  cases r <;> simp [options, Permitted]

structure Window where
  before : List Letter
  name : Option String
  deriving DecidableEq

def span (x : Request) (e : Edge) := x.left ++ [x.rim.vowel, e.late]

def assemble (x : Request) : List (Edge × Window) :=
  (paths x).map fun e => (e, ⟨span x e, citation x⟩)

def Prepared (x : Request) (e : Edge) (m : Window) :=
  Domain x ∧ Permitted x.rim e ∧ m = ⟨span x e, some "sup"⟩

theorem assemble_iff (x : Request) (e : Edge) (m : Window) :
    (e,m) ∈ assemble x ↔ Prepared x e m := by
  by_cases h : Domain x
  · have hc := (citation_iff x).mpr h.2
    simp [assemble, paths_eq, h, hc, options_iff, Prepared, eq_comm]
    constructor
    · rintro ⟨_,he,rfl,hm⟩
      exact ⟨he,hm⟩
    · rintro ⟨he,hm⟩
      exact ⟨e,he,rfl,hm⟩
  · simp [assemble, paths_eq, h, Prepared]

def first : Pass Request Edge Window where
  accepts := Domain
  allows := Prepared
  run := assemble
  checked := assemble_iff
  progress x := by
    constructor
    · intro h
      have ne : ∃ e, Permitted x.rim e := by
        cases x.rim <;> simp [Permitted]
      obtain ⟨e,he⟩ := ne
      exact ⟨e,_,h,he,rfl⟩
    · rintro ⟨_,_,h,_,_⟩
      exact h

/-! The next pass sees the full preceding material, with the actual
intervener in place. The sound law tests the whole proposed output.
Outside its positive domain this one local operation preserves s. -/

def write (xs : List Letter) (sym : Sound) := xs ++ [lit sym, lit .u]

def site (xs : List Letter) : Retroflexion.Site :=
  { before := xs, after := [lit .u], out := write xs .«ṣ» }

def changes (m : Window) :=
  SibilantLimits.suffixS {site := site m.before, inAffix := m.name == some "sup"}

theorem marked_iff (m : Window) :
    changes m = true ↔ m.name = some "sup" ∧
      SibilantCases.throughGap (site m.before) = true := by
  unfold changes
  rw [SibilantLimits.exactSuffixS.iff_spec, SibilantCases.exactGap.iff_spec]
  simp [SibilantLimits.SuffixSSpec, SibilantLimits.Triggered, SibilantCases.ThroughGapSpec,
    Retroflexion.Input, Retroflexion.Result, site, write, and_comm]

theorem changes_iff (m : Window) :
    changes m = true ↔ m.name = some "sup" ∧ Governs m.before.reverse := by
  rw [marked_iff, SibilantCases.exactGap.iff_spec]
  simp [SibilantCases.ThroughGapSpec, Retroflexion.Input, Retroflexion.Result, site, write]

def onset (m : Window) : Sound := if changes m then .«ṣ» else .s

def Realized (m : Window) (sym : Sound) (w : List Letter) :=
  m.name = some "sup" ∧
  ((Governs m.before.reverse ∧ sym = .«ṣ») ∨ (¬ Governs m.before.reverse ∧ sym = .s)) ∧
  w = m.before ++ [lit sym, lit .u]

def emit (m : Window) : List (Sound × List Letter) :=
  if m.name == some "sup" then [(onset m, write m.before (onset m))] else []

theorem emit_iff (m : Window) (sym : Sound) (w : List Letter) :
    (sym,w) ∈ emit m ↔ Realized m sym w := by
  by_cases h : m.name = some "sup" <;> by_cases g : Governs m.before.reverse <;>
    simp [emit, Realized, onset, changes_iff, h, g, write] <;>
    intro he <;> rw [he]

def second : Pass Window Sound (List Letter) where
  accepts m := m.name = some "sup"
  allows := Realized
  run := emit
  checked := emit_iff
  progress m := by
    constructor
    · intro h
      exact ⟨onset m, write m.before (onset m), (emit_iff _ _ _).mp (by simp [emit,h])⟩
    · rintro ⟨_,_,h,_,_⟩
      exact h

theorem feeds : first.Feeds second := by
  intro x e m h
  obtain ⟨_,_,rfl⟩ := (show Prepared x e m from h)
  rfl

def grammar := first.chain second feeds

/-- A criterion on the *input* stem. For a genuine r the immediately
preceding sound is itself iṇ. For both outcomes of ru one must inspect
the vowel beyond the intervening ḥ or s. -/
def required (r : Rim) : Sound := if r = .shortA then .s else .«ṣ»

theorem reached (x : Request) (e : Edge) (h : Permitted x.rim e) :
    Governs (span x e).reverse ↔ x.rim ≠ .shortA := by
  rw [← Retroflexion.governs_iff]
  have near (xs : List Letter) (a b : Letter) :
      Retroflexion.governs (xs ++ [a,b]).reverse =
        (Retroflexion.cause b || (Retroflexion.intervenes b && Retroflexion.cause a)) := by
    simp [Retroflexion.governs]
  rw [span, near]
  cases hr : x.rim <;> cases e <;> simp [hr, Permitted] at h <;> decide

def expected (x : Request) (e : Edge) :=
  x.left ++ [x.rim.vowel, e.late, lit (required x.rim), lit .u]

theorem realized_iff (x : Request) (e : Edge) (h : Permitted x.rim e)
    (sym : Sound) (w : List Letter) :
    Realized ⟨span x e,some "sup"⟩ sym w ↔ sym = required x.rim ∧ w = expected x e := by
  have g := reached x e h
  simp only [Realized, g, true_and]
  by_cases hr : x.rim = .shortA <;>
    simp [required, expected, span, hr] <;> intro he <;> rw [he]

def History (x : Request) (e : Edge) (m : Window) (sym : Sound) (w : List Letter) :=
  Domain x ∧ Permitted x.rim e ∧ m = ⟨span x e,some "sup"⟩ ∧
  sym = required x.rim ∧ w = expected x e

-- connects: Panini.Certified.Sibilants | Panini.Certified.SibilantLimits | history_iff | Carry both possible interveners and the surviving original r to the marked suffix, certifying the complete pre-assimilation history.
theorem history_iff (x : Request) (e : Edge) (m : Window) (sym : Sound) (w : List Letter) :
    ((e,m,sym),w) ∈ grammar.run x ↔ History x e m sym w := by
  rw [grammar.checked]
  change Prepared x e m ∧ Realized m sym w ↔ _
  constructor
  · rintro ⟨⟨d,h,rfl⟩,a⟩
    exact ⟨d,h,rfl,(realized_iff x e h sym w).mp a⟩
  · rintro ⟨d,h,rfl,a⟩
    exact ⟨⟨d,h,rfl⟩,(realized_iff x e h sym w).mpr a⟩

theorem forms_iff (x : Request) (w : List Letter) :
    w ∈ grammar.outputs x ↔ Domain x ∧ ∃ e, Permitted x.rim e ∧ w = expected x e := by
  constructor
  · intro hw
    obtain ⟨⟨⟨e,m,sym⟩,out⟩,hr,rfl⟩ := List.mem_map.mp hw
    obtain ⟨d,h,_,_,a⟩ := (history_iff x e m sym out).mp hr
    exact ⟨d,e,h,a⟩
  · rintro ⟨d,e,h,rfl⟩
    exact List.mem_map.mpr ⟨((e,⟨span x e,some "sup"⟩,required x.rim),expected x e),
      (history_iff _ _ _ _ _).mpr ⟨d,h,rfl,rfl,rfl⟩,rfl⟩

/-- Every admissible intermediate, even the second member of a pair,
has a completed witness. -/
theorem progress (x : Request) (e : Edge) (m : Window) (h : (e,m) ∈ assemble x) :
    ∃ sym w, ((e,m,sym),w) ∈ grammar.run x :=
  first.continues second feeds h

theorem productive (x : Request) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

/-- Two acyclic passes. The first tests two initial contacts and expands
only a surviving visarga. Each surviving window has one deterministic
continuation, with structural list operations on the input sounds. -/
theorem multiplicity (x : Request) :
    (grammar.run x).length = if Domain x then (if x.rim.fromRu then 2 else 1) else 0 := by
  by_cases h : Domain x
  · have hc := (citation_iff x).mpr h.2
    cases hr : x.rim <;>
      simp [grammar, Pass.chain, first, second, assemble, paths_eq, h, hr, options, hc, emit,
        Rim.fromRu]
  · simp [grammar, Pass.chain, first, assemble, paths_eq, h]

theorem bound (x : Request) : (grammar.run x).length ≤ 2 := by
  rw [multiplicity]
  cases x.rim.fromRu <;> by_cases h : Domain x <;> simp [h]

private def havis : Request := ⟨[lit .h,lit .a,lit .v],.shortI,.loc,3,true⟩
private def payas : Request := ⟨[lit .p,lit .a,lit .y],.shortA,.loc,3,true⟩
private def gir : Request := ⟨[lit .g],.longIr,.loc,3,true⟩

theorem contrasts :
    grammar.outputs havis =
      [[lit .h,lit .a,lit .v,lit .i,.visarga,lit .«ṣ»,lit .u],
       [lit .h,lit .a,lit .v,lit .i,lit .s,lit .«ṣ»,lit .u]] ∧
    grammar.outputs payas =
      [[lit .p,lit .a,lit .y,lit .a,.visarga,lit .s,lit .u],
       [lit .p,lit .a,lit .y,lit .a,lit .s,lit .s,lit .u]] ∧
    grammar.outputs gir = [[lit .g,.simple .ii,lit .r,lit .«ṣ»,lit .u]] := by decide

theorem controls :
    grammar.outputs {havis with count := 2} = [] ∧
    grammar.outputs {havis with cas := .nom, count := 1} = [] ∧
    grammar.outputs {havis with continuous := false} = [] ∧
    changes ⟨[lit .i,lit .s],some "sup"⟩ = true ∧
    changes ⟨[lit .i,lit .s],some "su"⟩ = false ∧
    changes ⟨[lit .i,.num,lit .s],some "sup"⟩ = false := by decide

end Panini.Whole.NamedRetro
