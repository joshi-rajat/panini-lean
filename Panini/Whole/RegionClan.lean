import Panini.Certified.Lineage
import Panini.Certified.FeminineDerivations
import Panini.Certified.StemOptions
import Panini.Whole.Pass

/-!
# Territorial patronymics, homonymous ṇya and the locus of luk

The input is an analyzed genitive with the decision to derive already made.
It supplies a normalized lexeme, its phonemes and vṛddha analysis, country
and warrior lexicons, denotation, and the index of what is counted. The
suffix denotes the head of the genitive construction. A different counted
index permits, for example, plural possessors of one individual. We take
the derivative's feminine reference and feminine gender to coincide here.
The output is a list of morphological constituents with markers intact on
a surviving affix. Its right context is arbitrary.

Kāśikā on 4.1.151, 168–178, including the ruler extension, the contrast
of the two Kuru suffixes, the reinstatement of añ, and the scope of 178
over 177 alone
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
Kāśikā on 2.4.62, including the test that plurality comes from this suffix
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/

The nonterritorial comparison is restricted to the general descent use
of Kuru in 151. No other 150–167 grants or rank determinations, supplements
for Pāṇḍu or Colādi, fifth-chapter derivations, or subsequent feminine
formation, phonology and inflection. The scoring below is a policy for this
group, with no linguistic claim for inconsistent input analyses.
-/

namespace Panini.Whole.RegionClan
open Panini.Certified

structure Request where
  site : Lineage.Site
  landNames : List String
  warriorNames : List String := []
  denotesLand : Bool := false
  headIsKing : Bool := false
  eastern : Bool := false
  gender : StemOptions.Gender := .masc
  number : Nat := 1
  counted : Nat := 2
  following : List String := []

def Request.stem (x : Request) := x.site.frame.stem

inductive Route where
  | ordinary | country | restored | magadha | kosala | kuru | salva
  deriving DecidableEq, Repr

def authority : Route → Lineage.Authority
  | .ordinary => .other
  | .country => .country
  | .restored => .restored
  | .magadha => .magadha
  | .kosala => .kosala
  | .kuru => .kuru
  | .salva => .salva

def suffix : Route → String
  | .ordinary | .kuru => "ṇya"
  | .country | .restored => "añ"
  | .magadha => "aṇ"
  | .kosala => "ñyaṅ"
  | .salva => "iñ"

def territory (x : Request) (a : String) : Lineage.Territory :=
  ⟨⟨x.site, x.site.frame.source, x.stem, a⟩, x.landNames, x.warriorNames,
   x.denotesLand, x.headIsKing⟩

def derivative (x : Request) (g : Route) : Lineage.Derivative :=
  ⟨authority g, territory x (suffix g)⟩

abbrev Event := Nat × String × Lineage.Label

def event (x : Request) (g : Route) : Event :=
  (x.site.frame.source, suffix g, if g = .ordinary then .other else .tadraja)

def familyUse (x : Request) : FeminineDerivations.Descent.RuleUse :=
  ⟨{toFrame := x.site.frame, feminine := x.gender == .fem}, x.site.ksatriya,
    false, false, false, .other "luk", .attach x.site.frame.source x.stem (.other "ṇya"),
    some (.other "ṇya"), false⟩

def Ordinary (x : Request) :=
  x.stem = "kuru" ∧ x.site.ksatriya = false ∧ FamilyNames.Descent x.site.frame

def Territorial (x : Request) :=
  Lineage.SourceUse (territory x "añ") ∧
    FamilyNames.Descent {x.site.frame with sense := .offspring}

def Domain (x : Request) := 0 < x.number ∧ (Ordinary x ∨ Territorial x)

def Fits (x : Request) (g : Route) : Prop :=
  if g = .ordinary then Ordinary x else Lineage.Chartered (derivative x g)

/-- Each trial constructs its own affix occurrence. The territorial assignment
checks the local grant under precisely this source and this meaning. -/
def trial (x : Request) (g : Route) :=
  if g = .ordinary then
    x.stem == "kuru" && FeminineDerivations.Descent.kuru (familyUse x)
  else Lineage.assign ⟨derivative x g, event x g⟩

private theorem plain_iff (x : Request) (k : x.stem = "kuru") :
    FeminineDerivations.Descent.kuru (familyUse x) = true ↔
    x.site.ksatriya = false ∧ FamilyNames.Descent x.site.frame := by
  have name : x.site.frame.stem = "kuru" := k
  rw [FeminineDerivations.Descent.exactKuru.iff_spec]
  simp [FeminineDerivations.Descent.kuruSpec, FeminineDerivations.Descent.Kurvadi,
    familyUse, FamilyNames.Eligible, name, k, FeminineDerivations.Descent.kuruPlain, and_comm]

theorem trial_iff (x : Request) (g : Route) : trial x g = true ↔ Fits x g := by
  by_cases h : g = .ordinary
  · simp only [trial, Fits, h, if_true, Ordinary, Bool.and_eq_true, beq_iff_eq]
    exact and_congr_right (plain_iff x)
  · simp [trial, Fits, h, Lineage.exactTadraja.iff_spec, Lineage.Assigned,
      event, derivative, territory, Lineage.Derivative.suffix]

private theorem regionalGate {x : Request} {a : String} {c : Lineage.Condition}
    (h : Lineage.RegionalSpec c (territory x a)) : Territorial x :=
  ⟨h.1, h.2.1⟩

private theorem supported {x : Request} {g : Route} (h : Fits x g) :
    Ordinary x ∨ Territorial x := by
  cases g with
  | ordinary => exact .inl h
  | _ =>
    right
    simp only [Fits, derivative, authority, Lineage.Chartered, reduceCtorEq,
      if_false] at h
    exact regionalGate h

private theorem baseline {x : Request} (h : Territorial x) : Fits x .country :=
  ⟨h.1, h.2, rfl, rfl, rfl⟩

/-! The territorial default yields to each exception. In particular 172
supersedes both 168 and 170 for Kuru, and the short-i branch wins over
the two-vowel branch for Kunti (171, 176). The restored pair is excluded
from 171 already. Higher positions for lexical 169 and 173 make the
implementation deterministic even on artificial feature collisions.
Ordinary Kuru and the territorial reading are disjoint. -/

def rank : Route → Nat
  | .ordinary => 6
  | .restored => 5
  | .salva => 4
  | .kuru => 3
  | .kosala => 2
  | .magadha => 1
  | .country => 0

def Wins (x : Request) (g : Route) :=
  0 < x.number ∧ Fits x g ∧ ∀ h, Fits x h → h = g ∨ rank h < rank g

def order : List Route := [.ordinary, .restored, .salva, .kuru, .kosala, .magadha, .country]

def choose (x : Request) : Option Route :=
  if 0 < x.number then order.find? (trial x) else none

private theorem listed (g : Route) : g ∈ order := by cases g <;> decide

private theorem descending :
    order.Pairwise (fun a b => rank b < rank a) := by decide

private theorem first {xs : List Route} {p : Route → Bool} {g : Route}
    (sorted : xs.Pairwise (fun a b => rank b < rank a))
    (found : xs.find? p = some g) :
    ∀ h ∈ xs, p h = true → h = g ∨ rank h < rank g := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨before, rest⟩ := List.pairwise_cons.mp sorted
    rcases List.find?_cons_eq_some.mp found with ⟨_, rfl⟩ | ⟨no, e⟩
    · intro h mem _
      exact (List.mem_cons.mp mem).imp_right (before h)
    · intro h mem yes
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [yes] at no
      · exact ih rest e h mem yes

theorem unique {x : Request} {g h : Route} (a : Wins x g) (b : Wins x h) : g = h := by
  rcases a.2.2 h b.2.1 with e | l
  · exact e.symm
  rcases b.2.2 g a.2.1 with e | r
  · exact e
  · exact absurd l (Nat.not_lt_of_ge (Nat.le_of_lt r))

private theorem winner {x : Request} {g : Route} (e : choose x = some g) : Wins x g := by
  unfold choose at e
  split at e
  · next pos =>
    refine ⟨pos, (trial_iff ..).mp (List.find?_some e), fun h fit => ?_⟩
    exact first descending e h (listed h) ((trial_iff ..).mpr fit)
  · contradiction

private theorem starts {x : Request} (d : Domain x) : ∃ g, choose x = some g := by
  have witness : ∃ g, Fits x g := by
    rcases d.2 with h | h
    · exact ⟨.ordinary, h⟩
    · exact ⟨.country, baseline h⟩
  obtain ⟨g, hg⟩ := witness
  cases e : choose x with
  | some a => exact ⟨a, rfl⟩
  | none =>
    rw [choose, if_pos d.1] at e
    exact False.elim ((List.find?_eq_none.mp e) g (listed g) ((trial_iff ..).mpr hg))

theorem choose_iff (x : Request) (g : Route) : choose x = some g ↔ Wins x g := by
  refine ⟨winner, fun h => ?_⟩
  obtain ⟨u, e⟩ := starts ⟨h.1, supported h.2.1⟩
  exact e.trans (congrArg some (unique (winner e) h))

abbrev Stage := Request × Route

def introduce : Pass Request Event Stage where
  accepts := Domain
  allows x t m := Wins x m.2 ∧ m.1 = x ∧ t = event x m.2
  run x := (choose x).toList.map fun g => (event x g, x, g)
  checked := by
    rintro x t ⟨y,g⟩
    simp [choose_iff, and_comm, and_left_comm, and_assoc, eq_comm (a := x),
      eq_comm (a := event x g)]
  progress := by
    intro x
    constructor
    · intro d
      obtain ⟨g, e⟩ := starts d
      exact ⟨event x g, (x,g), winner e, rfl, rfl⟩
    · rintro ⟨_, _, h, _⟩
      exact ⟨h.1, supported h.2.1⟩

/-! ## The selected occurrence feeds both kinds of loss

Each test is made against the same residual sequence. If 175 and 177
both require loss there is only one affix to remove. The veto is
subtracted from 177 before combining the independent grounds.
-/

def bare (x : Request) := x.stem :: x.following
def full (x : Request) (g : Route) := x.stem :: suffix g :: x.following

def probe (x : Request) (g : Route) (out : List String) : Lineage.Loss :=
  ⟨derivative x g, x.gender == .fem, x.eastern, x.following, out⟩

def royal (x : Request) (g : Route) : StemOptions.Royal :=
  { left := [x.stem], token := (event x g).2.1, tail := x.following,
    result := (.luk, bare x), number := x.number, gender := x.gender,
    counted := x.counted, suffixReferent := x.site.frame.head,
    labels := if (event x g).2.2 = .tadraja then [.tadraja] else [] }

def localLuk (x : Request) (g : Route) :=
  let loss := probe x g (bare x)
  Lineage.perform Lineage.kamboja false loss ||
    Lineage.perform Lineage.threeLuk false loss ||
    (Lineage.perform Lineage.wholeA false loss &&
      !Lineage.perform Lineage.preserve true (probe x g (full x g)))

def erase (x : Request) (g : Route) :=
  localLuk x g || StemOptions.royalRun (royal x g)

def LocalLoss (x : Request) (g : Route) : Prop :=
  (authority g = .country ∧ x.stem = "kamboja") ∨
  (x.gender = .fem ∧
    (((x.stem = "avanti" ∨ x.stem = "kunti") ∧ authority g = .kosala) ∨
     (x.stem = "kuru" ∧ authority g = .kuru))) ∨
  (x.gender = .fem ∧ (suffix g = "añ" ∨ suffix g = "aṇ") ∧
    ¬(x.eastern = true ∨ x.stem ∈ Lineage.bharga ∨ x.stem ∈ Lineage.yaudheya))

def OwnPlural (x : Request) :=
  3 ≤ x.number ∧ x.site.frame.head = x.counted ∧
    (x.gender = .masc ∨ x.gender = .neut)

def Drop (x : Request) (g : Route) :=
  LocalLoss x g ∨ (g ≠ .ordinary ∧ OwnPlural x)

private theorem earlier (x : Request) (g : Route) :
    (derivative x g).grant = authority g := rfl

private theorem base (x : Request) (g : Route) :
    (derivative x g).stem = x.stem := rfl

private theorem endMark (x : Request) (g : Route) :
    (derivative x g).suffix = suffix g := rfl

private theorem unblocked (a b : Prop) : (a ∧ ¬ (a ∧ b)) ↔ (a ∧ ¬ b) :=
  ⟨fun h => ⟨h.1, fun e => h.2 ⟨h.1,e⟩⟩, fun h => ⟨h.1, fun e => h.2 e.2⟩⟩

private theorem local_iff {x : Request} {g : Route} (h : Fits x g) :
    localLuk x g = true ↔ LocalLoss x g := by
  have short :
      (Lineage.perform Lineage.wholeA false (probe x g (bare x)) &&
       !Lineage.perform Lineage.preserve true (probe x g (full x g))) = true ↔
      Lineage.WholeASpec (probe x g (bare x)) ∧
        ¬Lineage.ExemptSpec (probe x g (bare x)) := by
    rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Lineage.exactShortA.iff_spec,
      Lineage.exactVeto.iff_spec]
    change (_ ∧ bare x = bare x) ∧ ¬(Lineage.WholeASpec (probe x g (bare x)) ∧
      Lineage.ExemptSpec (probe x g (bare x)) ∧ full x g = full x g) ↔ _
    simp only [and_true, unblocked]
  simp only [localLuk, Bool.or_eq_true, short]
  simp only [Lineage.exactKamboja.iff_spec,
    Lineage.exactThree.iff_spec, Lineage.Delete, Lineage.ThreeSpec,
    Lineage.WholeASpec, Lineage.ExemptSpec, probe, base, earlier, endMark, beq_iff_eq]
  by_cases e : g = .ordinary
  · subst g
    simp [LocalLoss, derivative, Lineage.Chartered, authority, suffix]
  · have hist : Lineage.Chartered (derivative x g) := by simpa [Fits, e] using h
    simp [hist, LocalLoss, bare, or_assoc, and_assoc]

theorem erase_iff {x : Request} {g : Route} (h : Fits x g) :
    erase x g = true ↔ Drop x g := by
  rw [erase, Bool.or_eq_true, local_iff h, StemOptions.exactRoyal.iff_spec]
  by_cases e : g = .ordinary <;>
    simp [Drop, OwnPlural, StemOptions.RoyalLoss, StemOptions.Several,
      StemOptions.Removed, royal, event, e, bare]

/-- A derivation records whether the actual affix was removed. -/
def Edit (x : Request) (g : Route) (b : Bool) (out : List String) :=
  (b = true ∧ Drop x g ∧ out = bare x) ∨ (b = false ∧ ¬Drop x g ∧ out = full x g)

def edit (x : Request) (g : Route) : Bool × List String :=
  let b := erase x g
  (b, if b then bare x else full x g)

theorem edit_iff {x : Request} {g : Route} (h : Fits x g) (b : Bool) (y : List String) :
    (b, y) = edit x g ↔ Edit x g b y := by
  by_cases d : Drop x g
  · simp [edit, Edit, d, (erase_iff h).mpr d]
  · have no : erase x g = false := by simpa using mt (erase_iff h).mp d
    simp [edit, Edit, d, no]

def realize : Pass Stage Bool (List String) where
  accepts m := Fits m.1 m.2
  allows m b out := Fits m.1 m.2 ∧ Edit m.1 m.2 b out
  run m := if trial m.1 m.2 then [edit m.1 m.2] else []
  checked := by
    rintro ⟨x, g⟩ b y
    by_cases h : Fits x g
    · simp [trial_iff, h, edit_iff h]
    · simp [trial_iff, h]
  progress := by
    rintro ⟨x,g⟩
    constructor
    · intro h
      exact ⟨(edit x g).1, (edit x g).2, h, (edit_iff h _ _).mp rfl⟩
    · rintro ⟨_, _, h, _⟩
      exact h

theorem feeds : introduce.Feeds realize := by
  rintro x _ ⟨y, g⟩ ⟨w, e, _⟩
  change y = x at e
  subst y
  exact w.2.1

/-- Two finite stages. At most seven grant trials in the search and one
realization of the winner. All scans are structural on finite lists. -/
def grammar := introduce.chain realize feeds

theorem admits (x : Request) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

theorem bound (x : Request) : (grammar.run x).length ≤ 1 := by
  simp only [grammar, Pass.chain, introduce, realize]
  cases choose x with
  | none => simp
  | some g => by_cases e : trial x g = true <;> simp [e]

-- connects: Panini.Certified.Lineage | Panini.Certified.StemOptions | trace | Derive the grant and tadrāja status from the analyzed genitive, then test local deletion, its veto and own-reference plural loss on that occurrence.
theorem trace (x y : Request) (t : Event) (g : Route) (b : Bool) (out : List String) :
    ((t, (y,g), b), out) ∈ grammar.run x ↔
      y = x ∧ t = event x g ∧ Wins x g ∧ Edit x g b out := by
  rw [grammar.checked]
  change (Wins x g ∧ y = x ∧ t = event x g) ∧ (Fits y g ∧ Edit y g b out) ↔ _
  constructor
  · rintro ⟨⟨w, rfl, e⟩, _, body⟩
    exact ⟨rfl, e, w, body⟩
  · rintro ⟨rfl, e, w, body⟩
    exact ⟨⟨w, rfl, e⟩, w.2.1, body⟩

theorem forms (x : Request) (out : List String) :
    out ∈ grammar.outputs x ↔ ∃ g b, Wins x g ∧ Edit x g b out := by
  rw [Pass.outputs, List.mem_map]
  constructor
  · rintro ⟨⟨⟨t, ⟨y, g⟩, b⟩, z⟩, h, rfl⟩
    exact ⟨g, b, ((trace ..).mp h).2.2⟩
  · rintro ⟨g, b, w, e⟩
    exact ⟨((event x g, (x,g), b), out), (trace ..).mpr ⟨rfl, rfl, w, e⟩, rfl⟩

/-- Project away the trace. Arbitrary right contexts still distinguish
loss from retention by the length of the residual list. -/
theorem loss_iff {x : Request} {g : Route} (w : Wins x g) :
    bare x ∈ grammar.outputs x ↔ Drop x g := by
  rw [forms]
  constructor
  · rintro ⟨u, b, win, body⟩
    obtain rfl := unique w win
    rcases body with ⟨_, d, _⟩ | ⟨_, _, e⟩
    · exact d
    · have len := congrArg List.length e
      simp [bare, full] at len
  · intro d
    exact ⟨g, true, w, .inl ⟨rfl, d, rfl⟩⟩

-- connects: Panini.Certified.FeminineDerivations | Panini.Certified.StemOptions | ordinary_retained | The 151 Kuru reading retains the very same ṇya which can disappear under territorial 172, even at an arbitrary plural count.
theorem ordinary_retained {x : Request} (n : 0 < x.number) (o : Ordinary x) :
    ∀ out, out ∈ grammar.outputs x ↔ out = x.stem :: "ṇya" :: x.following := by
  have w : Wins x .ordinary := by
    refine ⟨n, o, fun g _ => ?_⟩
    cases g <;> decide
  intro out
  rw [forms]
  constructor
  · rintro ⟨g, b, win, body⟩
    obtain rfl := unique win w
    simp [Edit, Drop, LocalLoss, full, authority, suffix] at body
    exact body.2
  · rintro rfl
    refine ⟨.ordinary, false, w, .inr ⟨rfl, ?_, rfl⟩⟩
    simp [Drop, LocalLoss, authority, suffix]

theorem kuru_wins {x : Request} (k : x.stem = "kuru") (n : 0 < x.number)
    (t : Territorial x) : Wins x .kuru := by
  have fit : Fits x .kuru := ⟨t.1, t.2, rfl, rfl, .inl k, rfl⟩
  refine ⟨n, fit, fun g h => ?_⟩
  cases g with
  | ordinary =>
    have o : Ordinary x := h
    rcases t.1.2 with ⟨_, yes⟩ | ⟨king, _⟩
    · have e : x.site.ksatriya = true := yes
      simp [o.2.1] at e
    · have e : x.site.frame.sense = .possession := king
      have f : x.site.frame.sense = .offspring := o.2.2.2.2.2.2
      simp [f] at e
  | restored =>
    have z : x.stem = "sālveya" ∨ x.stem = "gāndhāri" := h.2.2.2.2.1
    simp [k] at z
  | salva =>
    have z : x.stem ∈ Lineage.salvaParts ∨ x.stem = "pratyagratha" ∨
        x.stem = "kalakūṭa" ∨ x.stem = "aśmaka" := h.2.2.2.2.1
    simp [k, Lineage.salvaParts] at z
  | _ => decide

theorem territorial_kuru {x : Request} (k : x.stem = "kuru") (n : 0 < x.number)
    (t : Territorial x) :
    bare x ∈ grammar.outputs x ↔ x.gender = .fem ∨ OwnPlural x := by
  rw [loss_iff (kuru_wins k n t)]
  simp [Drop, LocalLoss, authority, suffix, k]

/-! ## Witnesses and controls

The same suffix spells ṇya in both analyses. Its ordinary use survives
even in the plural. Territorial Kuru has two vowels, hence also a live
170 proposal, which loses to 172. The second masculine plural control
counts an external referent. The examples stop at the marked sequence.
-/

private def nation (k : String) (sounds : List Lineage.Sound) : Request :=
  {site := {frame := {stem := k}, sounds := sounds, ksatriya := true}, landNames := [k]}

private def kurus : Request :=
  {nation "kuru" [.consonant "k", .vowel "u", .consonant "r", .vowel "u"] with
   number := 3, following := ["jas"]}

private def common : Request := {kurus with site := {kurus.site with ksatriya := false}}

example : trial kurus .magadha = true ∧ choose kurus = some .kuru ∧
    grammar.outputs kurus = [["kuru","jas"]] ∧
    choose common = some .ordinary ∧ grammar.outputs common = [["kuru","ṇya","jas"]] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

example : grammar.outputs {kurus with counted := 5} = [["kuru","ṇya","jas"]] ∧
    grammar.outputs {kurus with number := 1, gender := .fem, following := []} = [["kuru"]] :=
  ⟨rfl,rfl⟩

private def kunti : Request :=
  {nation "kunti" [.consonant "k",.vowel "u",.consonant "n",.consonant "t",.vowel "i"]
   with gender := .fem}

example : trial kunti .magadha = true ∧ choose kunti = some .kosala ∧
    grammar.outputs kunti = [["kunti"]] ∧
    grammar.outputs {kunti with gender := .masc} = [["kunti","ñyaṅ"]] :=
  ⟨rfl,rfl,rfl,rfl⟩

private def king : Request :=
  {site := {frame := {stem := "gāndhāri", sense := .possession},
            sounds := [.consonant "g",.vowel "ā",.consonant "n",.consonant "dh",
              .vowel "ā",.consonant "r",.vowel "i"], vrddha := true},
   landNames := ["gāndhāri"], warriorNames := ["gāndhāri"],
   denotesLand := true, headIsKing := true}

example : choose king = some .restored ∧ trial king .kosala = false ∧
    grammar.outputs king = [["gāndhāri","añ"]] ∧
    grammar.outputs {king with warriorNames := []} = [] ∧
    grammar.outputs {king with headIsKing := false} = [] := ⟨rfl,rfl,rfl,rfl,rfl⟩

private def madra : Request :=
  {nation "madra" [.consonant "m",.vowel "a",.consonant "d",.consonant "r",.vowel "a"]
   with gender := .fem}

private def anga : Request :=
  {nation "aṅga" [.vowel "a",.consonant "ṅ",.consonant "g",.vowel "a"]
   with gender := .fem, eastern := true, number := 4}

example : choose madra = some .magadha ∧ grammar.outputs madra = [["madra"]] ∧
    grammar.outputs anga = [["aṅga","aṇ"]] ∧
    grammar.outputs {anga with gender := .masc} = [["aṅga"]] := ⟨rfl,rfl,rfl,rfl⟩

private def kamb : Request := nation "kamboja"
  [.consonant "k",.vowel "a",.consonant "m",.consonant "b",.vowel "o",
   .consonant "j",.vowel "a"]

private def asma : Request := nation "aśmaka"
  [.vowel "a",.consonant "ś",.consonant "m",.vowel "a",.consonant "k",.vowel "a"]

example : choose kamb = some .country ∧ grammar.outputs kamb = [["kamboja"]] ∧
    grammar.outputs asma = [["aśmaka","iñ"]] ∧
    grammar.outputs {asma with number := 0} = [] ∧
    grammar.outputs {asma with site := {asma.site with
      frame := {asma.site.frame with governor := 9}}} = [] := ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.RegionClan
