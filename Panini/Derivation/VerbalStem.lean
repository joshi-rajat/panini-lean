import Panini.Grammar.Personal
import Panini.Batch.B035
import Panini.Batch.B126
import Panini.Batch.B127
import Panini.Batch.B128
import Panini.Batch.B156
import Panini.Batch.B159
import Panini.Batch.B168
import Panini.Batch.B174
import Panini.Batch.B175

/-!
# Thematic verbal stems with agreement and pada-sensitive root length

The input and the lexical readings are those of Grammar.Personal. We use
ordinary laṭ and loṭ, the unaugmented hi choice in the second singular
and no optional tātāṅ. The request supplies an analysis licensed for the
chosen verb, including valency. Argument counts and person are checked
by Personal. Karmakartṛ, Vedic options and lexical inference are excluded.

The output begins at the root, even when a preverb informed the choice of
pada. We stop before preverb attachment, accent and word-final changes
such as s to visarga. An ending is retained in the derivation even when
hi disappears. In particular the parasmaipada condition for kram still
applies to the root before śap or śyan in that branch.

For kram compare the Kāśikā and the discussion of hi under 7.3.76
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.3.43/
* https://sanskritvidya.com/panini/3/1/70
* https://sanskritvidya.com/hi/panini/7/3/76

For the two ordinary present-system suffixes and the grid of endings
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.68.htm
* https://sanskritvidya.com/hi/panini/3/4/78
* https://sanskritvidya.com/dhatu/pac
-/

namespace Panini.Derivation.VerbalStem

open Batch Grammar.Personal
open Batch.B018 (Pada Person Vacana)

def stemUse : B061.Role → B035.Following
  | .agent => .sarva .kartari
  | .object => .sarva .karma
  | .process => .sarva .bhava
  | _ => .outside

/-- Among these lexical inputs only kram belongs to the optional list.
The preverb parameter of B035 matters to yas alone. Preverbs are still
available to the separate pada calculation in Personal. -/
def stages (v : Verb) (r : B061.Role) : List B035.Stage :=
  B035.vikarana .bhvadi (root v) none .ordinary (stemUse r)

def lexical : Verb → B174.Stem
  | .kram .. => ⟨"kr", 'a', "m"⟩
  | .pac _ => ⟨"p", 'a', "c"⟩
  | .upaRam => ⟨"r", 'a', "m"⟩

def sign : B035.Affix → B174.Affix
  | .shyan => .shyan
  | .shap => .shap
  | .yak => .yak
  | _ => .other

def series : Pada → B174.Pada
  | .parasmai => .parasmai
  | .atmane => .atmane

/-- The series comes from the selected tiṅ slot. The root treatment
uses the vikaraṇa identity before that identity is lost in spelling. -/
def graded (v : Verb) (d : Pada) (a : B035.Stage) : B035.Stage :=
  let base := B174.change (lexical v) { affix := sign a.sign, pada := series d }
  { a with left := base.toList }

def branches (v : Verb) (r : B061.Role) (d : Pada) : List B035.Stage :=
  (stages v r).map (graded v d)

-- coverage: 3.1.67 | stage_iff | Yak is confined to the supplied patient and impersonal readings of the three roots.
-- coverage: 3.1.68 | stage_iff | All three roots admit ordinary śap in agent use, distinct from yak.
-- coverage: 3.1.70 | stage_iff | In this domain only agentive kram also admits śyan.
-- connects: Panini.Grammar.Personal | Panini.Batch.B035 | stage_iff | The role in the agreement request determines the available vikaraṇas on exactly the same root.
theorem stage_iff (v : Verb) (r : B061.Role) (a : B035.Stage) :
    a ∈ stages v r ↔
      a.left = (lexical v).text.toList ∧ a.right = [] ∧
      ((r = .agent ∧ (a.sign = .shap ∨ (root v = "kram" ∧ a.sign = .shyan))) ∨
       ((r = .object ∨ r = .process) ∧ a.sign = .yak)) := by
  rcases a with ⟨l, z, t⟩
  cases v <;> cases r <;>
    simp [stages, root, lexical, B174.Stem.text, stemUse, B035.vikarana,
      B035.agent, B035.variants, B035.regular, B035.suffixed,
      show "kram" ∈ B035.eight from by decide,
      show "pac" ∉ B035.eight from by decide,
      show "ram" ∉ B035.eight from by decide, and_comm, and_left_comm,
      and_assoc, and_or_left, or_and_right, or_comm]

-- coverage: 7.3.76 | kram_grades | Both available marked suffixes select long ā only with a parasmaipada ending.
-- connects: Panini.Batch.B035 | Panini.Batch.B174 | kram_grades | Each selected suffix is passed to the length decision before spelling out its body.
theorem kram_grades (p : B010.Preverbs) (s : B010.KramSense) (d : Pada) :
    (branches (.kram p s) .agent d).map B035.Stage.join =
      (if d = .parasmai then ["krāmya", "krāma"] else ["kramya", "krama"]) ∧
    (branches (.kram p s) .object d).map B035.Stage.join = ["kramya"] ∧
    (branches (.kram p s) .process d).map B035.Stage.join = ["kramya"] := by
  cases d <;> exact ⟨rfl, rfl, rfl⟩

structure Branch where
  ending : Grammar.Personal.Result
  stem : B035.Stage

def derive (m : Mood) (q : Request) : List Branch :=
  (Grammar.Personal.derive m q).flatMap fun x =>
    (branches q.verb q.role (B018.padaAt x.index)).map (Branch.mk x)

theorem mem_derive (m : Mood) (q : Request) (x : Branch) :
    x ∈ derive m q ↔
      ∃ p, plan m q = some p ∧ ∃ d ∈ p.evidence.padas,
        x.ending = finish m p d ∧ x.stem ∈ branches q.verb q.role d := by
  have back (d : Pada) (h : Person) (n : Vacana) :
      B018.padaAt (B018.selectTing d h n) = d := by cases d <;> cases h <;> cases n <;> decide
  rcases x with ⟨x, t⟩
  simp only [derive, List.mem_flatMap, List.mem_map, Branch.mk.injEq]
  constructor
  · rintro ⟨y, hy, a, ha, rfl, rfl⟩
    obtain ⟨p, hp, d, hd, rfl⟩ := (Grammar.Personal.mem_derive m q _).mp hy
    exact ⟨p, hp, d, hd, rfl, by simpa [finish, back] using ha⟩
  · rintro ⟨p, hp, d, hd, rfl, ht⟩
    exact ⟨_, (Grammar.Personal.mem_derive m q _).mpr ⟨p, hp, d, hd, rfl⟩,
      _, by simpa [finish, back] using ht, rfl, rfl⟩

theorem fiber_size (m : Mood) (q : Request) :
    (derive m q).length = (Grammar.Personal.texts m q).length * (stages q.verb q.role).length := by
  unfold derive Grammar.Personal.texts
  generalize Grammar.Personal.derive m q = rows
  induction rows with
  | nil => simp
  | cons x xs ih =>
    simp only [branches, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.succ_mul] at ih ⊢
    rw [ih, Nat.add_comm]

theorem count (m : Mood) (q : Request) :
    (derive m q).length = (Grammar.Personal.texts m q).length *
      (if q.role = .agent ∧ root q.verb = "kram" then 2 else 1) := by
  rw [fiber_size]
  by_cases h : Supported q
  · congr 1
    rcases q with ⟨v, a, o, c, r⟩
    cases r <;> simp only [Supported] at h <;> try contradiction
    all_goals cases v <;> rfl
  · simp [Grammar.Personal.texts, (Grammar.Personal.rejected_iff m q).mpr h]

theorem rejected_iff (m : Mood) (q : Request) :
    derive m q = [] ↔ ¬ Supported q := by
  rw [← List.length_eq_zero_iff, count]
  split <;> simp [Nat.mul_eq_zero, Grammar.Personal.texts, Grammar.Personal.rejected_iff]

/-- A four-way result needs both independent sources of optionality.
The selected pada will then influence how *both* stems are spelled. -/
-- coverage: 1.3.43 | four_iff | The optional bare kram pada choice combines with two suffix choices only for supported agent requests outside the three mandatory senses.
-- connects: Panini.Grammar.Personal | Panini.Batch.B035 | four_iff | Four derivations occur exactly when both tiṅ series and both kram stem markers are available.
theorem four_iff (m : Mood) (q : Request) :
    (derive m q).length = 4 ↔
      q.role = .agent ∧ q.agent.count ≠ 0 ∧
      ∃ s, q.verb = .kram .bare s ∧ s ≠ .unimpeded ∧ s ≠ .zeal ∧ s ≠ .expansion := by
  have bound : (Grammar.Personal.texts m q).length ≤ 2 := by
    unfold Grammar.Personal.texts Grammar.Personal.derive
    cases plan m q with
    | none => simp
    | some p =>
      rcases series_shape p.evidence with h | h | h | h <;> simp [h]
  rw [count]
  have size (b : Prop) [Decidable b] :
      (Grammar.Personal.texts m q).length * (if b then 2 else 1) = 4 ↔
      b ∧ (Grammar.Personal.texts m q).length = 2 := by
    by_cases hb : b <;> simp [hb] <;> omega
  rw [size, branching_iff]
  rcases q with ⟨v, a, o, c, r⟩
  cases v <;> simp [root, OptionalAgent, and_comm, and_left_comm, and_assoc]

/-! ## Resolve the boundary between thematic a and the personal ending

Only the last stem vowel is needed. B159 sees a simple stem, B168 sees
a short a and the ṅit status of the actual ending, and B156 sees the
same vowel for its hi test. In the two middle dual endings, iy before
t or th loses y. Neither class of dual is conflated with the initial
augment of uttama loṭ.
* https://sanskritvidya.com/panini/7/1/3
* https://sanskritvidya.com/panini/7/2/81
* https://brijs.github.io/ashtadhyayi-explorer/sutra/6.1.66/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/6.4.105/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/7.3.101/
-/

/-- SLP1 for the ending repertoire of Personal. No cross-boundary
digraphs can be introduced by the transcription. -/
def encode : List Char → List Char
  | 'j' :: 'h' :: rest => 'J' :: encode rest
  | 'd' :: 'h' :: rest => 'D' :: encode rest
  | 't' :: 'h' :: rest => 'T' :: encode rest
  | 'a' :: 'i' :: rest => 'E' :: encode rest
  | 'ā' :: rest => 'A' :: encode rest
  | c :: rest => c :: encode rest
  | [] => []

def spellEnding (xs : List Char) : String :=
  String.join (xs.map fun
    | 'J' => "jh" | 'D' => "dh" | 'T' => "th" | 'E' => "ai" | 'A' => "ā"
    | c => String.singleton c)

def expanded (e : Material) : List Char :=
  B159.jhEdit (.simple ['a']) (encode e.ending.toList)

def personalAffix (e : Material) (c : Char) (cs : List Char) : B175.Affix :=
  {kind := .sarvaTin, first := c, rest := cs, pit := e.pit}

def substituted (e : Material) : List Char :=
  match expanded e with
  | [] => []
  | c :: cs =>
    let a := personalAffix e c cs
    B168.processEnding ['a'] (.otherSarva a.ngit) a.text

/-- The only consonants after the new iy in this sample are t and th. -/
def glide (xs : List Char) : List Char :=
  match xs with
  | 'i' :: 'y' :: c :: cs =>
    let next := match c with
      | 't' => [B126.Phone.p .t]
      | 'T' => [B126.Phone.p .th]
      | _ => []
    if (B126.glideResidue (.p .y) next).isEmpty then 'i' :: c :: cs else xs
  | _ => xs

/-- The internal contacts used here each have a single outcome. -/
def vowelJoin (q : B127.Quantity) (v : B127.V) (rest : List Char) : String :=
  String.join (B127.alternatives (.internal q) (.plain v)) ++ spellEnding rest

def boundary (e : Material) : String :=
  let xs := glide (substituted e)
  if e.augment = "ā" then
    let joined := B128.homogeneous [] .a .short .a .long xs
    match joined with
    | 'A' :: 'E' :: rest => vowelJoin .long .ai rest
    | _ => spellEnding joined
  else match xs with
    | ['h', 'i'] => "a" ++ B156.suffix (.root "" "a") B156.hi false
    | 'i' :: rest => vowelJoin .short .i rest
    | 'a' :: rest => vowelJoin .short .a rest
    | 'e' :: rest => vowelJoin .short .e rest
    | c :: rest => spellEnding (B175.withEnding ['a'] (personalAffix e c rest))
    | [] => "a"

def render (b : Branch) : String :=
  String.mk b.stem.join.toList.dropLast ++ boundary b.ending.material

def forms (m : Mood) (q : Request) : List String := (derive m q).map render

/-- A check against an independently listed thematic paradigm, including
the last stem vowel and leaving final s unchanged. -/
def triplet : Mood → Pada → Person → String × String × String
  | .lat, .parasmai, .prathama => ("ati", "atas", "anti")
  | .lat, .parasmai, .madhyama => ("asi", "athas", "atha")
  | .lat, .parasmai, .uttama => ("āmi", "āvas", "āmas")
  | .lat, .atmane, .prathama => ("ate", "ete", "ante")
  | .lat, .atmane, .madhyama => ("ase", "ethe", "adhve")
  | .lat, .atmane, .uttama => ("e", "āvahe", "āmahe")
  | .lot, .parasmai, .prathama => ("atu", "atām", "antu")
  | .lot, .parasmai, .madhyama => ("a", "atam", "ata")
  | .lot, .parasmai, .uttama => ("āni", "āva", "āma")
  | .lot, .atmane, .prathama => ("atām", "etām", "antām")
  | .lot, .atmane, .madhyama => ("asva", "ethām", "adhvam")
  | .lot, .atmane, .uttama => ("ai", "āvahai", "āmahai")

def expected (m : Mood) (a : Agreement) (d : Pada) : String :=
  let row := triplet m d a.person
  match a.number with
  | .eka => row.1 | .dvi => row.2.1 | .bahu => row.2.2

-- connects: Panini.Grammar.Personal | Panini.Batch.B175 | boundary_grid | In both moods all 18 tiṅ slots with thematic a give the corresponding independently listed boundary.
theorem boundary_grid (m : Mood) (a : Agreement) (d : Pada) :
    let e := realize m a d
    spellEnding (encode e.ending.toList) = e.ending ∧ e.ending ≠ "" ∧
    boundary e = expected m a d := by
  rcases a with ⟨p, n⟩
  cases m <;> cases p <;> cases n <;> cases d <;> decide

-- coverage: 7.1.3 | boundary_edits | In these simple thematic stems jh expansion changes exactly the third plural in both moods and series.
-- coverage: 7.2.81 | boundary_edits | Initial ā becomes iy in precisely the two non-uttama middle dual endings of each mood.
-- coverage: 6.1.66 | boundary_edits | Only the new y before t or th is lost from the selected ending bodies.
-- connects: Panini.Grammar.Personal | Panini.Batch.B159 | boundary_edits | The actual material before jh expansion is taken from Personal.realize.
-- connects: Panini.Batch.B175 | Panini.Batch.B168 | boundary_edits | Non-pit sārvadhātuka status of the selected ending regulates the iy replacement.
-- connects: Panini.Batch.B168 | Panini.Batch.B126 | boundary_edits | The initial substitution supplies the glide deleted before the dual dental stop.
theorem boundary_edits (m : Mood) (a : Agreement) (d : Pada) :
    let e := realize m a d
    (expanded e ≠ encode e.ending.toList ↔ a.person = .prathama ∧ a.number = .bahu) ∧
    (substituted e ≠ expanded e ↔ d = .atmane ∧ a.number = .dvi ∧ a.person ≠ .uttama) ∧
    (glide (substituted e) ≠ substituted e ↔ substituted e ≠ expanded e) := by
  rcases a with ⟨p, n⟩
  cases m <;> cases p <;> cases n <;> cases d <;> decide

/-- The final a will be consumed by the boundary operation. This is the
independent specification of the material to its left. -/
def fronts (v : Verb) (r : B061.Role) (d : Pada) : List String :=
  match r with
  | .agent =>
    match v with
    | .kram .. => if d = .parasmai then ["krāmy", "krām"] else ["kramy", "kram"]
    | _ => [root v]
  | .object | .process => [root v ++ "y"]
  | _ => []

def front (t : B035.Stage) := String.mk t.join.toList.dropLast

theorem thematic (v : Verb) (r : B061.Role) (d : Pada) :
    (branches v r d).map front = fronts v r d ∧
    (branches v r d).all (fun t => t.join.toList.getLast? == some 'a') = true := by
  cases v <;> cases r <;> cases d <;> exact ⟨rfl, rfl⟩

def seriesForms (m : Mood) (v : Verb) (r : B061.Role) (p : Plan) : List String :=
  p.evidence.padas.flatMap fun d =>
    (fronts v r d).map (fun s => s ++ expected m p.agreement d)

/-- Exact sound outputs in derivation order, even on optional branches.
The left side computes using the tiṅ index, vikaraṇa and boundary edits.
The right side uses the selected plan and the independent paradigm. -/
-- connects: Panini.Grammar.Personal | Panini.Batch.B174 | forms_exact | The series decoded from each assigned tiṅ selects the corresponding kram allomorph for each agreement slot.
-- connects: Panini.Batch.B035 | Panini.Batch.B156 | forms_exact | Every generated vikaraṇa is a-final and can feed the short-a rule on the actual hi branch.
theorem forms_exact (m : Mood) (q : Request) :
    forms m q = match plan m q with
      | none => []
      | some p => seriesForms m q.verb q.role p := by
  have back (d : Pada) (h : Person) (n : Vacana) :
      B018.padaAt (B018.selectTing d h n) = d := by cases d <;> cases h <;> cases n <;> decide
  unfold forms derive Grammar.Personal.derive
  cases plan m q with
  | none => rfl
  | some p =>
    simp only [seriesForms, List.map_flatMap, List.flatMap_map]
    apply congrArg (fun f : Pada → List String => p.evidence.padas.flatMap f)
    funext d
    simp only [Function.comp_apply, finish, back, ← (thematic q.verb q.role d).1,
      List.map_map]
    apply List.map_inj_left.mpr
    intro t _
    simp only [Function.comp_apply, render, front, (boundary_grid m p.agreement d).2.2]

private theorem single_distinct (m : Mood) (p : Plan) (base : String) :
    (p.evidence.padas.flatMap fun d => [base ++ expected m p.agreement d]).Nodup := by
  have sep (a : Agreement) : expected m a .atmane ≠ expected m a .parasmai := by
    rcases a with ⟨h, n⟩
    cases m <;> cases h <;> cases n <;> decide
  have ne : base ++ expected m p.agreement .atmane ≠ base ++ expected m p.agreement .parasmai := by
    intro eq
    have h := congrArg String.data eq
    simp only [String.data_append] at h
    exact sep _ (congrArg String.mk (List.append_cancel_left h))
  rcases series_shape p.evidence with h | h | h | h <;> simp [h, ne, Ne.symm ne]

private theorem series_distinct (m : Mood) (v : Verb) (r : B061.Role) (p : Plan) :
    (seriesForms m v r p).Nodup := by
  cases r with
  | object | process => exact single_distinct m p (root v ++ "y")
  | agent =>
    cases v with
    | pac => exact single_distinct m p "pac"
    | upaRam => exact single_distinct m p "ram"
    | kram pre sense =>
      rcases p with ⟨⟨h,n⟩, e⟩
      simp only [seriesForms, fronts]
      rcases series_shape e with eq | eq | eq | eq <;>
        rw [eq] <;> cases m <;> cases h <;> cases n <;> decide
  | _ =>
    rcases series_shape p.evidence with h | h | h | h <;> simp [seriesForms, fronts, h]

theorem distinct_forms (m : Mood) (q : Request) : (forms m q).Nodup := by
  rw [forms_exact]
  cases plan m q with
  | none => exact List.nodup_nil
  | some p => exact series_distinct m q.verb q.role p

theorem forms_rejected_iff (m : Mood) (q : Request) :
    forms m q = [] ↔ ¬ Supported q := by
  simp [forms, rejected_iff]

theorem four_forms_iff (m : Mood) (q : Request) :
    (forms m q).length = 4 ↔
      q.role = .agent ∧ q.agent.count ≠ 0 ∧
      ∃ s, q.verb = .kram .bare s ∧ s ≠ .unimpeded ∧ s ≠ .zeal ∧ s ≠ .expansion := by
  rw [forms, List.length_map, four_iff]

/-! ## Which preceding operation accounts for the final boundary? -/

-- coverage: 6.1.97 | third_plural | Internal a plus the initial a of ant gives one short a across both series in both moods.
-- connects: Panini.Batch.B159 | Panini.Batch.B127 | third_plural | The jh expansion feeds the short-a internal contact before nt.
theorem third_plural (m : Mood) (d : Pada) :
    let e := realize m ⟨.prathama, .bahu⟩ d
    (expanded e).take 3 = ['a', 'n', 't'] ∧
      boundary e = "ant" ++ spellEnding ((expanded e).drop 3) := by
  cases m <;> cases d <;> decide

-- coverage: 6.1.87 | middle_duals | In the middle third and second dual, the i left by y deletion combines with thematic a as e.
-- connects: Panini.Batch.B126 | Panini.Batch.B127 | middle_duals | The residue after the dental-triggered y deletion supplies the i for guṇa.
theorem middle_duals (m : Mood) (p : Person) (h : p ≠ .uttama) :
    let e := realize m ⟨p, .dvi⟩ .atmane
    (substituted e).take 2 = ['i', 'y'] ∧
    glide (substituted e) = 'i' :: (substituted e).drop 2 ∧
    boundary e = "e" ++ spellEnding ((substituted e).drop 2) := by
  cases p <;> cases m <;> first | contradiction | decide

-- coverage: 7.3.101 | first_present | Present first-person m and v lengthen thematic a, with the vowel-initial middle singular as a control.
-- coverage: 3.4.92 | first_imperative | The ā augment of all first-person loṭ endings feeds the boundary before the personal ending.
-- coverage: 6.1.101 | first_imperative | Themed first-person loṭ merges a and ā, with the further ai contact isolated in the middle singular.
-- connects: Panini.Grammar.Personal | Panini.Batch.B128 | first_imperative | The selected first-person augment enters long-vowel merger.
theorem first_imperative (n : Vacana) (d : Pada) :
    let e := realize .lot ⟨.uttama, n⟩ d
    e.augment = "ā" ∧ e.pit = true ∧
    boundary e = (if d = .atmane ∧ n = .eka then "ai" else "ā" ++ e.ending) := by
  cases n <;> cases d <;> decide

theorem first_present (n : Vacana) (d : Pada) :
    let e := realize .lat ⟨.uttama, n⟩ d
    e.augment = "" ∧
    (e.ending.toList.head? ∈ [some 'm', some 'v'] ↔ d = .parasmai ∨ n ≠ .eka) ∧
    boundary e = (if d = .atmane ∧ n = .eka then "e" else "ā" ++ e.ending) := by
  cases n <;> cases d <;> decide

-- coverage: 3.4.87 | hi_only | The ordinary loṭ second singular parasmai slot alone supplies hi.
-- coverage: 6.4.105 | hi_only | In this thematic grid only hi leaves the short-a stem without audible ending material.
-- connects: Panini.Grammar.Personal | Panini.Batch.B156 | hi_only | Short-a deletion of hi is identified on the assigned slot across the entire grid.
theorem hi_only (m : Mood) (a : Agreement) (d : Pada) :
    let e := realize m a d
    (boundary e = "a" ↔ e.ending = "hi") ∧
    (e.ending = "hi" ↔ m = .lot ∧ a = ⟨.madhyama, .eka⟩ ∧ d = .parasmai) := by
  rcases a with ⟨h,n⟩
  cases m <;> cases h <;> cases n <;> cases d <;> decide

/-! ## Licensed readings and negative controls -/

def motion : Request := {verb := .kram .bare .go, agent := ⟨1,1⟩}

/-- The two hi branches show long ā despite loss of the entire ending.
In the zeal sense only the two short-vowel middle branches remain. -/
-- connects: Panini.Batch.B174 | Panini.Batch.B156 | kram_controls | The two long-vowel roots keep their grade across complete hi deletion.
theorem kram_controls :
    forms .lat motion = ["kramyate", "kramate", "krāmyati", "krāmati"] ∧
    (derive .lot (secondPerson motion.verb)).map
      (fun b => (b.stem.sign, b.ending.material.ending, render b)) =
      [(.shyan, "sva", "kramyasva"), (.shap, "sva", "kramasva"),
       (.shyan, "hi", "krāmya"), (.shap, "hi", "krāma")] ∧
    forms .lot (secondPerson (.kram .bare .zeal)) = ["kramyasva", "kramasva"] := by decide

-- coverage: 1.3.77 | cooking_controls | Explicit self-benefit provides both series in pac, while an intended beneficiary alone selects one.
theorem cooking_controls :
    forms .lat (cook (.intended 4)) = ["pace"] ∧
    forms .lat (cook (.intended 7)) = ["pacāmi"] ∧
    forms .lot (cook .explicitSelf) = ["pacāni", "pacai"] ∧
    forms .lat {cook .explicitSelf with role := .object, patient := some ⟨7,2⟩} =
      ["pacyete"] ∧
    forms .lat {cook .explicitSelf with role := .object, patient := some ⟨7,3⟩} =
      ["pacyante"] ∧
    forms .lat {cook .explicitSelf with role := .object, patient := none} = [] ∧
    forms .lat {cook .explicitSelf with role := .object, patient := some ⟨7,0⟩} = [] ∧
    forms .lot {cook .explicitSelf with role := .process} = [] := by decide

def readings (m : Mood) (q : Request) : List (String × B035.Affix) :=
  (derive m q).map fun b => (render b, b.stem.sign)

/-- Distinctness within a request does not extend to recovering a
vikaraṇa from the spelling across readings. The third singular middle
of agentive kram collides with its impersonal use. -/
theorem no_marker_from_spelling :
    ¬ ∃ recover : String → B035.Affix, ∀ (q : Request) (w : String) (a : B035.Affix),
      (w, a) ∈ readings .lat q → recover w = a := by
  rintro ⟨recover, h⟩
  have agent := h motion "kramyate" .shyan (by decide)
  have bhava := h {motion with role := .process} "kramyate" .yak (by decide)
  exact (by decide : B035.Affix.shyan ≠ .yak) (agent.symm.trans bhava)

end Panini.Derivation.VerbalStem
