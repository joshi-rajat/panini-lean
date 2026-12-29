import Panini.Derivation.CaseRealization
import Panini.Grammar.Personal

/-!
# Means and spatial support, from an event to a case-marked noun

We read sādhakatama as positive maximal efficacy in the speaker's
ranking, following B015. Selection is among participants. A tie leaves
candidates open. An analysis of one means does not simultaneously assign
all its possible roles. For div the argument is the dice in play, not a
stake in a transaction under 2.3.58. For hire it is the payment. We
test an unexpressed relation on an independent noun.

A location is supported through an agent or object. We test how an
additional object analysis changes this fact in the same scene. This is
a consequence in the model of the supplied location edges, not a claim
that some other spatial construal is impossible. No inferred edges,
universal location of omnipresent entities, or independent time relation.
We use B015's spatial resort reading of abhi-ni-viś. The abstract
examples kalyāṇe and pāpe are dealt with separately. The fasting
exception is the vārttika under 1.4.48.

Inflection has CaseRealization's scope, ordinary masculine and neuter
short-a nouns at pause. No exceptional declensions, pronouns, external
sandhi, or inference of the lexical sense or stem from a surface form.

Kāśikā on 1.4.42–48 and 2.3.2,13,18,36,58
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.45.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.47.htm
-/

namespace Panini.Derivation.InstrumentLocus

open Batch Grammar Integration
open B015 (Role Scene Activity SiteVerb)
open B063 (Case Count)
open Paradigm (Gender Cell)
open Roles (Choices Voice)
open CaseRealization (generate analyze)

/-! ## Positive maxima in the event -/

structure Task where
  event : Nat
  scene : Scene
  activity : Activity
  efficacy : Nat → Nat

def Task.Best (t : Task) (x : Nat) : Prop :=
  x ∈ t.scene.participants ∧ 0 < t.efficacy x ∧
    ∀ y ∈ t.scene.participants, t.efficacy y ≤ t.efficacy x

def Task.roles (t : Task) (x : Nat) : List Role :=
  B015.means t.activity t.scene.participants t.efficacy x

private def once : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then once xs else x :: once xs

private theorem mem_once (x : Nat) (xs : List Nat) : x ∈ once xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [once]
  | cons y ys ih =>
    rw [once]
    split
    · rename_i hy
      rw [ih]
      by_cases h : x = y <;> simp [h, hy, ih]
    · simp [ih]

def Task.candidates (t : Task) : List Nat :=
  (once t.scene.participants).filter fun x => (t.roles x).contains .karana

theorem nodup (t : Task) : t.candidates.Nodup := by
  have unique (xs : List Nat) : (once xs).Nodup := by
    induction xs with
    | nil => exact List.nodup_nil
    | cons y ys ih =>
      rw [once]
      split <;> simp_all [mem_once]
  exact List.Pairwise.filter _ (unique _)

-- coverage: 1.4.42 | candidates_iff | Enumerate all tied best means among actual participants, excluding zero contributions.
theorem candidates_iff (t : Task) (x : Nat) : x ∈ t.candidates ↔ t.Best x := by
  simp [Task.candidates, mem_once, Task.roles, B015.instrument_maximum, Task.Best, and_assoc]

private theorem attained (f : Nat → Nat) (xs : List Nat) (h : 0 < B015.peak f xs) :
    ∃ x ∈ xs, f x = B015.peak f xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [B015.peak] at h ⊢
    by_cases he : B015.peak f xs ≤ f a
    · exact ⟨a, .head _, (Nat.max_eq_left he).symm⟩
    · rw [Nat.max_eq_right (by omega)] at h ⊢
      obtain ⟨x, hx, hp⟩ := ih h
      exact ⟨x, .tail _ hx, hp⟩

theorem empty_iff (t : Task) :
    t.candidates = [] ↔ ∀ x ∈ t.scene.participants, t.efficacy x = 0 := by
  constructor
  · intro h x hx
    apply Nat.eq_zero_of_not_pos
    intro hne
    have hp : 0 < B015.peak t.efficacy t.scene.participants := by
      have he := (B015.peak_le t.efficacy t.scene.participants _).mp
        (Nat.le_refl _) x hx
      omega
    obtain ⟨y, hy, eq⟩ := attained _ _ hp
    have hm : y ∈ t.candidates := (candidates_iff ..).mpr
      ⟨hy, by omega, (B015.peak_le ..).mp (Nat.le_of_eq eq.symm)⟩
    rw [h] at hm
    contradiction
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨hm, hp, _⟩ := (candidates_iff ..).mp hx
    rw [h x hm] at hp
    contradiction

theorem tie_iff (t : Task) (x y : Nat) (hx : x ∈ t.candidates)
    (hy : y ∈ t.scene.participants) :
    y ∈ t.candidates ↔ t.efficacy y = t.efficacy x := by
  rw [candidates_iff] at hx ⊢
  constructor
  · intro h
    exact Nat.le_antisymm (hx.2.2 y hy) (h.2.2 x hx.1)
  · intro eq
    refine ⟨hy, ?_, ?_⟩ <;> rw [eq]
    · exact hx.2.1
    · exact hx.2.2

/-! ## Conditioning the analysis of the means on a second phrase

A scene lists objects established independently of the queried choice.
Only the karman alternative adds a new potential support. -/

def Supported (s : Scene) (z : Nat) : Prop :=
  ∃ y, (y,z) ∈ s.locations ∧
    ((y ∈ s.participants ∧ ∀ w, (w,y) ∉ s.controls) ∨ y ∈ s.objects)

-- coverage: 1.4.45 | support_iff | A site needs an edge from a participant with no incoming dependency, or from an object.
theorem support_iff (s : Scene) (z : Nat) :
    B015.supports s z = true ↔ Supported s z := by
  have he := B015.bare_locus s .pac z
  simp [B015.siteRole, B015.shift, B015.independent_agent] at he
  exact he

def commit (s : Scene) (x : Nat) (r : Role) : Scene :=
  if r = .karman then {s with objects := x :: s.objects} else s

theorem support_commit (s : Scene) (x z : Nat) (r : Role) :
    B015.supports (commit s x r) z = true ↔
      Supported s z ∨ (r = .karman ∧ (x,z) ∈ s.locations) := by
  rw [support_iff]
  by_cases hr : r = .karman
  · simp only [commit, if_true, Supported, hr, true_and, List.mem_cons]
    constructor
    · rintro ⟨y, h, ha | rfl | ho⟩
      · exact .inl ⟨y, h, .inl ha⟩
      · exact .inr h
      · exact .inl ⟨y, h, .inr ho⟩
    · rintro (⟨y, h, ha | ho⟩ | h)
      · exact ⟨y, h, .inl ha⟩
      · exact ⟨y, h, .inr (.inr ho)⟩
      · exact ⟨x, h, .inr (.inl rfl)⟩
  · simp [commit, hr]

def Task.analyses (t : Task) (x : Nat) (site : Option Nat) : List Role :=
  (t.roles x).filter fun r => site.all (B015.supports (commit t.scene x r))

def Compatible (t : Task) (x : Nat) (site : Option Nat) (r : Role) : Prop :=
  ∀ z, site = some z → Supported t.scene z ∨
    (r = .karman ∧ (x,z) ∈ t.scene.locations)

theorem analyses_iff (t : Task) (x : Nat) (site : Option Nat) (r : Role) :
    r ∈ t.analyses x site ↔
      t.Best x ∧
      (r = .karana ∨ (r = .karman ∧ t.activity = .divPlay) ∨
        (r = .sampradana ∧ t.activity = .fixedTermHire)) ∧
      Compatible t x site r := by
  have hr : r ∈ t.roles x ↔ t.Best x ∧
      (r = .karana ∨ (r = .karman ∧ t.activity = .divPlay) ∨
        (r = .sampradana ∧ t.activity = .fixedTermHire)) := by
    unfold Task.roles Task.Best
    cases r <;> cases t.activity <;> simp [B015.means, B015.prominent, B015.peak_le]
    all_goals split <;> simp_all
  rw [Task.analyses, List.mem_filter, hr, and_assoc]
  cases site <;> simp [Compatible, support_commit]


def unexpressed (e x : Nat) : Role → Choices
  | .karana => Roles.rows [] ⟨e,x,.karana⟩ .plain
  | .karman => Roles.rows [] ⟨e,x,.karman⟩ .plain
  | .sampradana => Roles.rows [] ⟨e,x,.sampradana⟩ .plain
  | _ => fun _ => []

def toolRows (t : Task) (x : Nat) (site : Option Nat := none) : Choices :=
  fun n => (t.analyses x site).flatMap fun r => unexpressed t.event x r n

private theorem row_iff (t : Task) (x : Nat) (site : Option Nat) (n : B026.Count)
    (c : Case) :
    c ∈ toolRows t x site n ↔
      (c = .instr ∧ .karana ∈ t.analyses x site) ∨
      (c = .acc ∧ .karman ∈ t.analyses x site) ∨
      (c = .dat ∧ .sampradana ∈ t.analyses x site) := by
  rw [toolRows, List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, hc⟩
    cases r <;> simp [unexpressed, Roles.rows, B024.expressed, B024.assign,
      B024.roleCases, B024.objectCases, B024.optionalDative, Roles.localRow] at hc
    all_goals simp [hc, hr]
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact ⟨_, h, .head _⟩

-- coverage: 1.4.42 | means_cases | An independently mentioned means has an instrumental route exactly at positive maximal efficacy.
-- coverage: 1.4.43 | means_cases | Dice used in play additionally allow the accusative route through object designation.
-- coverage: 1.4.44 | means_cases | The same ranking allows a dative alternative only for fixed-term hire among the four activities.
-- connects: Panini.Batch.B015 | Panini.Batch.B024 | means_cases | Infer activity, participation and relative rank from the possible case rows of one means.
theorem means_cases (t : Task) (x : Nat) (n : B026.Count) (c : Case) :
    c ∈ toolRows t x none n ↔
      t.Best x ∧ (c = .instr ∨ c = .acc ∧ t.activity = .divPlay ∨
        c = .dat ∧ t.activity = .fixedTermHire) := by
  cases c <;> simp [row_iff, analyses_iff, Compatible]

-- coverage: 1.4.45 | new_support | If no agent or old object supports the location, the new location requires the actual edge from a newly designated object.
-- connects: Panini.Batch.B015 | Panini.Grammar.Roles | new_support | Conditioning on an otherwise unsupported location removes the instrumental choice for dice. Neither of the hire readings suffices.
theorem new_support (t : Task) (x z : Nat) (h : ¬ Supported t.scene z)
    (n : B026.Count) (c : Case) :
    c ∈ toolRows t x (some z) n ↔
      c = .acc ∧ t.Best x ∧ t.activity = .divPlay ∧ (x,z) ∈ t.scene.locations := by
  simp [row_iff, analyses_iff, Compatible, h, and_assoc]

theorem established (t : Task) (x z : Nat) (h : Supported t.scene z) :
    toolRows t x (some z) = toolRows t x none := by
  have ht : t.analyses x (some z) = t.analyses x none := by
    have hall (r : Role) : B015.supports (commit t.scene x r) z = true :=
      (support_commit ..).mpr (.inl h)
    simp [Task.analyses, hall]
  funext n
  rw [toolRows, toolRows, ht]

/-! ## Same spelling, different analyses

Two case rows can be selected by different constructions, at different
counts. Keep the complete cells so both interpretations of a shared
word can be recovered. -/

def Overlap (q r : Choices) (stem : String) (g : Gender)
    (c d : Case) (k l : Nat) : Prop :=
  ∃ n m word, ((c, n), word) ∈ generate q stem g k ∧
    ((d, m), word) ∈ generate r stem g l

-- connects: Panini.Derivation.CaseRealization | Panini.Grammar.Paradigm | overlap_iff | Spellings shared across two constructions are characterized by licensed cases, the actual count columns and the paradigm ambiguity table.
theorem overlap_iff (q r : Choices) {stem b : String} (hb : Retroflex.base? stem = some b)
    (g : Gender) (c d : Case) (k l : Nat) :
    Overlap q r stem g c d k l ↔
      ∃ n m, NumberCase.number? k = some n ∧ NumberCase.number? l = some m ∧
      c ∈ q (Roles.nominalCount n) ∧ d ∈ r (Roles.nominalCount m) ∧
      (d,m) ∈ Paradigm.readings g c n := by
  simp only [Overlap, CaseRealization.generate_iff, CaseRealization.mem_analyze,
    Paradigm.analyze, hb, Paradigm.mem_search_iff, ← Paradigm.syncretism_iff b]
  constructor
  · rintro ⟨n, m, w, ⟨hn, wx, cx⟩, hm, wy, cy⟩
    exact ⟨n, m, hn, hm, cx, cy, w, wx, wy⟩
  · rintro ⟨n, m, hn, hm, cx, cy, w, wx, wy⟩
    exact ⟨n, m, w, ⟨hn, wx, cx⟩, hm, wy, cy⟩

-- coverage: 1.4.44 | hire_pair | A single inflected dependent can realize both payment analyses exactly at dual counts of positively maximal means in fixed-term hire.
-- connects: Panini.Batch.B015 | Panini.Grammar.Paradigm | hire_pair | The dative is a genuine second reading even when its word coincides with the instrumental.
theorem hire_pair (t : Task) (x : Nat) {stem b : String} (hb : Retroflex.base? stem = some b)
    (g : Gender) (k l : Nat) :
    Overlap (toolRows t x) (toolRows t x) stem g .instr .dat k l ↔
      t.Best x ∧ t.activity = .fixedTermHire ∧ k = 2 ∧ l = 2 := by
  have hc (n m : Count) : (Case.dat,m) ∈ Paradigm.readings g .instr n ↔
      n = .du ∧ m = .du := by cases g <;> cases n <;> cases m <;> decide
  rw [overlap_iff _ _ hb, ← (NumberCase.count_iff k).2.2.1, ← (NumberCase.count_iff l).2.2.1]
  simp only [hc, means_cases]
  constructor
  · rintro ⟨_, _, hn, hm, ⟨h, _⟩, ⟨_, h'⟩, rfl, rfl⟩
    exact ⟨h, by simpa using h', hn, hm⟩
  · rintro ⟨h, ha, hn, hm⟩
    exact ⟨.du, .du, hn, hm, ⟨h, .inl trivial⟩, ⟨h, .inr (.inr ⟨trivial, ha⟩)⟩, rfl, rfl⟩

-- coverage: 1.4.43 | dice_distinct | The two dice case forms can never coincide in the short-a inventory, even when their numbers are unknown.
theorem dice_distinct (t : Task) (x : Nat) {stem b : String}
    (hb : Retroflex.base? stem = some b) (g : Gender) (k l : Nat) :
    ¬ Overlap (toolRows t x) (toolRows t x) stem g .instr .acc k l := by
  rw [overlap_iff _ _ hb]
  rintro ⟨n,m,_,_,_,_,h⟩
  revert h
  cases g <;> cases n <;> cases m <;> decide


/-! ## The site itself as a dependent -/

def locative (z : Nat) : Choices :=
  fun _ => (B025.placeCases (.stay z) z false).map CaseRealization.middleRow

theorem locative_eq (z : Nat) (n : B026.Count) : locative z n = [.loc] := by
  simp [locative, B025.placeCases, CaseRealization.middleRow]

structure Noun where
  stem : String
  gender : Gender
  count : Nat
  deriving DecidableEq, Repr

abbrev Item := Cell × String

def Noun.inflect (p : Noun) (q : Choices) :=
  generate q p.stem p.gender p.count

/-- The order of the pair is the means, then the location. This is
not a claim about word order in a sentence. -/
def pair (t : Task) (x z : Nat) (p l : Noun) : List (Item × Item) :=
  (p.inflect (toolRows t x (some z))).flatMap fun w =>
    (l.inflect (locative z)).map (w, ·)

-- coverage: 2.3.36 | new_pair_iff | The locative in the second phrase can depend on an object analysis of the first. Both independently supplied nouns must pass the stem and count tests.
-- connects: Panini.Batch.B015 | Panini.Derivation.CaseRealization | new_pair_iff | Recover the specific activity, maximum and location edge forced by two simultaneously licensed words.
-- connects: Panini.Batch.B025 | Panini.Grammar.Paradigm | new_pair_iff | The second word retains only its locative reading from the full paradigm.
theorem new_pair_iff (t : Task) (x z : Nat) (h : ¬ Supported t.scene z)
    (p l : Noun) (c d : Case) (n m : Count) (w y : String) :
    (((c,n),w), ((d,m),y)) ∈ pair t x z p l ↔
      t.Best x ∧ t.activity = .divPlay ∧ (x,z) ∈ t.scene.locations ∧
      c = .acc ∧ d = .loc ∧
      NumberCase.number? p.count = some n ∧ NumberCase.number? l.count = some m ∧
      (c,n) ∈ Paradigm.analyze p.stem p.gender w ∧
      (d,m) ∈ Paradigm.analyze l.stem l.gender y := by
  simp [pair, Noun.inflect, CaseRealization.generate_iff, CaseRealization.mem_analyze,
    new_support t x z h, locative_eq, and_assoc, and_comm, and_left_comm]

/-! ## Promotion of an established site

Voice here has just two readings. In the active the ending expresses
an agent. In the passive it expresses the queried site itself as object,
so that reading is unavailable until the site is promoted. We do not
rule out a passive of some independent object or an impersonal bhāva
construction. Agent identity is supplied. The site remains unexpressed
in the active. There are no other exponents or special motion-goal cases.
-/

structure Location where
  scene : Scene
  event : Nat
  actor : Nat
  site : Nat

def root : SiteVerb → String
  | .shi => "śī" | .stha => "sthā" | .aas => "ās" | .vishSpatial => "viś"
  | .vasDwell | .vasFast => "vas" | .pac => "pac"

def placeRows (l : Location) (v : SiteVerb) (ps : List String) (voice : Voice) : Choices :=
  match B015.siteRole l.scene v ps l.site with
  | some .karman =>
    let u : B061.Use := {root := root v, objectId := some l.site}
    Roles.finiteRows u l.event l.actor voice l.site .karman
  | some .adhikarana => if voice = .active then locative l.site else fun _ => []
  | _ => fun _ => []

def objectCase : Voice → Case
  | .active => .acc | .passive => .nom

-- coverage: 1.4.45 | place_eq | Mere adjacency to a verb cannot supply a locative when neither agent nor object supports the site.
-- coverage: 2.3.2 | place_eq | A promoted unexpressed location takes the ordinary accusative. The finite object reading leaves only the intrinsic nominative.
-- connects: Panini.Batch.B015 | Panini.Grammar.Roles | place_eq | A single spatial relation determines whether a finite object reading is possible, and its case under both voices.
-- connects: Panini.Batch.B025 | Panini.Batch.B061 | place_eq | A nonpromoted locative and the promoted object are mutually exclusive branches of the same analysis.
theorem place_eq (l : Location) (v : SiteVerb) (ps : List String) (voice : Voice)
    (n : B026.Count) :
    placeRows l v ps voice n =
      if B015.supports l.scene l.site then
        if B015.shift v ps then [objectCase voice]
        else if voice = .active then [.loc] else []
      else [] := by
  unfold placeRows B015.siteRole
  cases hs : B015.supports l.scene l.site with
  | false => rfl
  | true =>
    cases hd : B015.shift v ps with
    | false => cases voice <;> simp [locative_eq]
    | true =>
      let u : B061.Use := {root := root v, objectId := some l.site}
      have h := Roles.finite_object u l.event l.actor l.site rfl voice n
      cases voice <;> exact h

theorem place_iff (l : Location) (v : SiteVerb) (ps : List String) (voice : Voice)
    (n : B026.Count) (c : Case) :
    c ∈ placeRows l v ps voice n ↔ Supported l.scene l.site ∧
      ((B015.shift v ps = true ∧ c = objectCase voice) ∨
       (B015.shift v ps = false ∧ voice = .active ∧ c = .loc)) := by
  rw [place_eq, ← support_iff]
  cases B015.supports l.scene l.site <;> cases B015.shift v ps <;> cases voice <;> simp

theorem promoted_iff (l : Location) (v : SiteVerb) (ps : List String) (voice : Voice)
    (n : B026.Count) :
    objectCase voice ∈ placeRows l v ps voice n ↔
      B015.siteRole l.scene v ps l.site = some .karman := by
  rw [place_iff, B015.site_object, support_iff]
  cases voice <;> simp [objectCase]

-- coverage: 1.4.46 | posture | For lying, standing and sitting only adhi promotes an established location. There is no ordinary locative alternative then.
theorem posture (l : Location) (v : SiteVerb) (hv : v ∈ [.shi, .stha, .aas])
    (ps : List String) (voice : Voice) (n : B026.Count) :
    (objectCase voice ∈ placeRows l v ps voice n ↔
      Supported l.scene l.site ∧ ps = ["adhi"]) ∧
    (.loc ∈ placeRows l v ps .active n ↔
      Supported l.scene l.site ∧ ps ≠ ["adhi"]) := by
  rw [promoted_iff, B015.posture_locus _ _ _ _ hv, support_iff]
  have he : B015.shift v ps = decide (ps = ["adhi"]) := by
    simp at hv
    rcases hv with rfl | rfl | rfl <;> rfl
  simp [place_iff, he, objectCase]

-- coverage: 1.4.48 | dwell | Exactly the four dwelling prefixes promote. At the same supported site upa in fasting leaves the locative and excludes this passive.
theorem dwell (l : Location) (ps : List String) (voice : Voice) (n : B026.Count) :
    (objectCase voice ∈ placeRows l .vasDwell ps voice n ↔
      Supported l.scene l.site ∧ ps ∈ [["upa"], ["anu"], ["adhi"], ["ā"]]) ∧
    (.loc ∈ placeRows l .vasFast ["upa"] .active n ↔ Supported l.scene l.site) ∧
    placeRows l .vasFast ["upa"] .passive n = [] := by
  rw [promoted_iff, (B015.dwelling_locus ..).1, support_iff]
  simp [place_eq, ← support_iff, B015.shift]


/-! ## Which ambiguities survive the role change?

An active object takes the accusative and a grammatical object
expressed by the finite ending leaves nominative case on its separate
noun. Changing that expression need not alter the surface word.
Changing from a location to an object is a different comparison. -/

private theorem upa_shift (l : Location) (v : Voice) (n : B026.Count) :
    objectCase v ∈ placeRows l .vasDwell ["upa"] v n ↔ Supported l.scene l.site := by
  rw [(dwell ..).1]
  simp

-- coverage: 1.4.48 | fasting_collision | With upa the unpromoted site of fasting can sound identical to the promoted dwelling site only across a specific neuter number contrast.
-- connects: Panini.Batch.B015 | Panini.Grammar.Paradigm | fasting_collision | The semantic contrast is hidden by the neuter locative singular and direct dual precisely when the site itself has support.
theorem fasting_collision (l : Location) (v : Voice) {stem b : String}
    (hb : Retroflex.base? stem = some b) (g : Gender) (k m : Nat) :
    Overlap (placeRows l .vasFast ["upa"] .active)
      (placeRows l .vasDwell ["upa"] v) stem g .loc (objectCase v) k m ↔
      Supported l.scene l.site ∧ g = .neuter ∧ k = 1 ∧ m = 2 := by
  have hc (n t : Count) :
      (objectCase v, t) ∈ Paradigm.readings g .loc n ↔
        g = .neuter ∧ n = .sg ∧ t = .du := by
    cases v <;> cases g <;> cases n <;> cases t <;> decide
  have hf (n : B026.Count) : .loc ∈ placeRows l .vasFast ["upa"] .active n ↔
      Supported l.scene l.site := (dwell l [] .active n).2.1
  rw [overlap_iff _ _ hb, ← (NumberCase.count_iff k).2.1, ← (NumberCase.count_iff m).2.2.1]
  simp only [hf, upa_shift, hc]
  constructor
  · rintro ⟨_, _, hn, ht, hs, _, hg, rfl, rfl⟩
    exact ⟨hs, hg, hn, ht⟩
  · rintro ⟨hs, hg, hn, ht⟩
    exact ⟨.sg, .du, hn, ht, hs, hs, hg, rfl, rfl⟩

-- connects: Panini.Grammar.Roles | Panini.Grammar.Paradigm | voice_collision | Read off the exact circumstances in which changing the finite exponent does not distinguish the two direct cases at fixed count.
theorem voice_collision (l : Location) (v : SiteVerb) (ps : List String)
    {stem b : String} (hb : Retroflex.base? stem = some b) (g : Gender) (k : Nat) :
    Overlap (placeRows l v ps .active) (placeRows l v ps .passive)
      stem g .acc .nom k k ↔
      B015.siteRole l.scene v ps l.site = some .karman ∧
        k ≠ 0 ∧ (g = .neuter ∨ k = 2) := by
  have hc (n : Count) : (Case.nom,n) ∈ Paradigm.readings g .acc n ↔
      g = .neuter ∨ n = .du := by cases n <;> cases g <;> decide
  rw [overlap_iff _ _ hb, ne_eq, ← (NumberCase.count_iff k).1, ← (NumberCase.count_iff k).2.2.1]
  change (∃ n t, NumberCase.number? k = some n ∧ NumberCase.number? k = some t ∧
    objectCase .active ∈ placeRows l v ps .active (Roles.nominalCount n) ∧
    objectCase .passive ∈ placeRows l v ps .passive (Roles.nominalCount t) ∧
    (Case.nom,t) ∈ Paradigm.readings g .acc n) ↔ _
  simp only [promoted_iff]
  cases he : NumberCase.number? k <;> simp [hc, and_assoc]

/-! ## Two tests on viś

In the agent construction we separately compute the underlying taṄ
ending of 1.3.17. Preverbs are in surface order. The earlier selector
reads them back from the root, ignoring any verbal augments. The
abhi-ni test sees both particles in order. Only the spatial use is
fed through that test.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.17.htm
-/

def left (ps : List String) (n : Nat) : List B009.Left :=
  List.replicate n .augment ++ ps.reverse.map
    (fun p => .upasarga (if p = "ni" then .ni else .other))

def grant (ps : List String) (n : Nat) (a : Personal.Agreement) :=
  B009.plain .vish {left := left ps n} (Personal.grantSlot a)

private theorem nearest (ps : List String) (n : Nat) :
    B009.preverb (left ps n) = some .ni ↔ ∃ xs, ps = xs ++ ["ni"] := by
  induction n with
  | succ n ih => simpa only [left, List.replicate_succ, List.cons_append, B009.preverb] using ih
  | zero =>
    constructor
    · intro h
      cases hp : ps.reverse with
      | nil => simp [left, hp, B009.preverb] at h
      | cons x xs =>
        have hx : x = "ni" := by
          by_cases hh : x = "ni"
          · exact hh
          · simp [left, hp, B009.preverb, hh] at h
        exact ⟨xs.reverse, by simpa [hx] using congrArg List.reverse hp⟩
    · rintro ⟨xs, rfl⟩
      simp [left, B009.preverb]

-- coverage: 1.3.17 | grant_iff | The ni condition on the agent ending allows verbal augments and checks the nearest preverb, not the whole abhi-ni sequence.
theorem grant_iff (ps : List String) (n : Nat) (a : Personal.Agreement)
    (e : B009.Ending) :
    grant ps n a = some e ↔
      (∃ xs, ps = xs ++ ["ni"]) ∧ e.slot = Personal.grantSlot a := by
  have hs (s : B009.Slot) (f : B009.Frame) :
      B009.plain .vish f s = some e ↔
        B009.preverb f.left = some .ni ∧ e.slot = s := by
    simp [B009.plain, B009.agent_iff, B009.lexical, B009.independent, B009.reciprocal,
      B009.exchanged, B009.conditioned_iff, B009.samSeries]
  rw [grant, hs, nearest]

def resort (l : Location) (ps : List String) (n : Nat) (a : Personal.Agreement)
    (p : Noun) : List (Item × B009.Ending) :=
  (grant ps n a).toList.flatMap fun e =>
    (p.inflect (placeRows l .vishSpatial ps .active)).map (·, e)

-- coverage: 1.4.47 | resort_iff | Recover both ordered prefixes from the spatial accusative with a granted agent ending. The mere presence of ni does not suffice.
-- connects: Panini.Batch.B009 | Panini.Batch.B015 | resort_iff | Project the same preverbs to role promotion and personal ending assignment.
-- connects: Panini.Grammar.Personal | Panini.Derivation.CaseRealization | resort_iff | The nominal count and the independently selected verbal slot are both checked in the inverse.
theorem resort_iff (l : Location) (ps : List String) (n : Nat) (a : Personal.Agreement)
    (p : Noun) (e : B009.Ending) (k : Count) (word : String) :
    (((.acc,k),word),e) ∈ resort l ps n a p ↔
      Supported l.scene l.site ∧ ps = ["abhi","ni"] ∧ e.slot = Personal.grantSlot a ∧
      NumberCase.number? p.count = some k ∧
      (Case.acc,k) ∈ Paradigm.analyze p.stem p.gender word := by
  have he (i : B026.Count) : .acc ∈ placeRows l .vishSpatial ps .active i ↔
      Supported l.scene l.site ∧ ps = ["abhi", "ni"] := by
    change objectCase .active ∈ _ ↔ _
    rw [promoted_iff, B015.resort_locus, support_iff]
  have hx : (((.acc,k),word),e) ∈ resort l ps n a p ↔
      grant ps n a = some e ∧ ((.acc,k),word) ∈
        generate (placeRows l .vishSpatial ps .active) p.stem p.gender p.count := by
    simp [resort, Noun.inflect]
    constructor
    · rintro ⟨_, hg, _, _, _, hw, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      exact ⟨hg, hw⟩
    · rintro ⟨hg, hw⟩
      exact ⟨_, hg, _, _, _, hw, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  rw [hx, grant_iff, CaseRealization.generate_iff, CaseRealization.mem_analyze, he]
  constructor
  · rintro ⟨⟨_, hs⟩, hk, hp, hu, hm⟩
    exact ⟨hu, hm, hs, hk, hp⟩
  · rintro ⟨hs, rfl, he', hk, hp⟩
    exact ⟨⟨⟨["abhi"], rfl⟩, he'⟩, hk, hp, hs, rfl⟩


/-- The two explicit abstract examples with the noun abhiniveśa are
taken as loci, following the Kāśikā's conditioned variation. This is a
lexical contrast with the spatial construction, not a free option on
every word with abhi and ni. -/
inductive Topic where
  | good | evil
  deriving DecidableEq, Repr

def Topic.stem : Topic → String
  | .good => "kalyāṇa" | .evil => "pāpa"

def attachment : Choices := fun _ => [Roles.nominalRow (B026.ordinary .locus)]

-- coverage: 1.4.47 | attachment_contrast | The nonpromoted locus in the two supplied abstract examples remains distinguishable at the same number from an accusative. No unconstrained doublet is introduced.
theorem attachment_contrast (l : Location) (t : Topic) (k : Nat) :
    ¬ Overlap attachment (placeRows l .vishSpatial ["abhi", "ni"] .active)
      t.stem .neuter .loc .acc k k := by
  obtain ⟨b, hb⟩ : ∃ b, Retroflex.base? t.stem = some b := by
    cases t
    · exact ⟨"kalyāṇ", by decide⟩
    · exact ⟨"pāp", by decide⟩
  rw [overlap_iff _ _ hb]
  rintro ⟨n, m, hn, hm, _, _, e⟩
  have he := Option.some.inj (hn.symm.trans hm)
  subst m
  revert e
  cases n <;> decide

/-! ## Inflected examples and rejection controls -/

private def demo (a : Activity) : Task :=
  ⟨7, ⟨[1,2,2,3], [(1,2), (1,3)], [], [(2,4)]⟩, a,
    fun x => if x = 1 then 0 else if x ≤ 3 then 2 else 10⟩

private def here : Location := ⟨⟨[1], [], [], [(1,4)]⟩, 7, 1, 4⟩

theorem dice_example :
    let t := demo .divPlay
    let dice : Noun := ⟨"akṣa", .masc, 3⟩
    let board : Noun := ⟨"phalaka", .neuter, 1⟩
    t.candidates = [2,3] ∧
    dice.inflect (toolRows t 2) = [((.instr,.pl),"akṣaiḥ"), ((.acc,.pl),"akṣān")] ∧
    pair t 2 4 dice board = [(((.acc,.pl),"akṣān"), ((.loc,.sg),"phalake"))] ∧
    pair t 3 4 dice board = [] ∧
    pair (demo .fixedTermHire) 2 4 ⟨"paṇa", .masc, 3⟩ board = [] ∧
    dice.inflect (toolRows t 4) = [] := by decide

theorem hire_example :
    let q := toolRows (demo .fixedTermHire) 2
    generate q "paṇa" .masc 1 = [((.instr,.sg),"paṇena"), ((.dat,.sg),"paṇāya")] ∧
    generate q "paṇa" .masc 2 = [((.instr,.du),"paṇābhyām"), ((.dat,.du),"paṇābhyām")] ∧
    analyze q "paṇa" .masc "paṇābhyām" = [(.instr,.du), (.dat,.du)] ∧
    analyze (toolRows (demo .outrightPurchase) 2) "paṇa" .masc "paṇābhyām" =
      [(.instr,.du)] ∧
    generate q "paṇa" .masc 0 = [] := by decide

theorem resort_example :
    let a : Personal.Agreement := ⟨.prathama, .eka⟩
    let village : Noun := ⟨"grāma", .masc, 1⟩
    resort here ["abhi","ni"] 0 a village = [(((.acc,.sg),"grāmam"), .ta)] ∧
    resort here ["ni"] 0 a village = [(((.loc,.sg),"grāme"), .ta)] ∧
    resort here ["ni","abhi"] 0 a village = [] ∧
    grant ["abhi","ni"] 1 a = some .ta ∧
    generate attachment Topic.good.stem .neuter 1 = [((.loc,.sg),"kalyāṇe")] ∧
    generate attachment Topic.evil.stem .neuter 1 = [((.loc,.sg),"pāpe")] := by decide

theorem site_controls :
    let village : Noun := ⟨"grāma", .masc, 1⟩
    village.inflect (placeRows here .shi ["adhi"] .active) = [((.acc,.sg),"grāmam")] ∧
    village.inflect (placeRows here .shi ["adhi"] .passive) = [((.nom,.sg),"grāmaḥ")] ∧
    village.inflect (placeRows here .vasDwell ["upa"] .active) = [((.acc,.sg),"grāmam")] ∧
    village.inflect (placeRows here .vasFast ["upa"] .active) = [((.loc,.sg),"grāme")] ∧
    analyze (placeRows here .vasFast ["upa"] .active) "vana" .neuter "vane" = [(.loc,.sg)] ∧
    analyze (placeRows here .vasDwell ["upa"] .active) "vana" .neuter "vane" = [(.acc,.du)] ∧
    analyze (placeRows here .vasDwell ["upa"] .passive) "vana" .neuter "vane" = [(.nom,.du)] := by
  decide

end Panini.Derivation.InstrumentLocus
