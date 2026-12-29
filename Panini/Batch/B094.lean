import Std

/-!
# 4.4.120–139 · Vedic taddhitas

Sources: the project's pinned ashtadhyayi-com/data, entries 44120–44139,
and the Kāśikāvṛtti at [4.4](https://ashtadhyayi.com/kashika/17), especially
4.4.75 (default yat), 4.4.110 (chandas), 4.4.124–127 (exceptions and luk),
4.4.128–132 (matvartha) and 4.4.137–139 (ya versus yat).
[Text with examples](https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/चतुर्थः_पादः).

The functions compute selected suffixes on analyzed IAST lemmas, in the
restricted domain of Vedic designations. Empty results mean no derivation
*here*. We assume semantic compatibility of the paraphrase and do not parse
texts, resolve competing rules elsewhere, or generate accents and inflections.
The stem renderer models only the combinations used in the examples below.
-/

namespace Panini.Batch.B094

inductive Usage where
  | vedicName | elsewhere
  deriving DecidableEq, Repr

/-- `aN` denotes aṇ and `nya` denotes ña. -/
inductive Affix where
  | yat | aN | matup | nya | kha | yal | ina | ya | gha
  deriving DecidableEq, Repr

/-- On asura, aśvin and madhu, the first vowel is a short a. -/
private def strengthenA : List Char → List Char
  | [] => []
  | 'a' :: rest => 'ā' :: rest
  | c :: rest => c :: strengthenA rest

/-- Restricted rendering after inner suffix deletion, before feminine formation
and case endings. The shared -ya realization preserves distinct input markers.
The -yā simplification is for haviṣyā, the -u alternation for yātu and madhu. -/
def render (w : String) (a : Affix) : String :=
  let rev := w.toList.reverse
  let cut := match rev with
    | 'a' :: rest | 'ī' :: rest => String.mk rest.reverse
    | _ => w
  match a with
  | .yat | .ya | .yal =>
    let stem := match rev with
      | 'ā' :: 'y' :: rest => String.mk rest.reverse
      | 'u' :: rest => String.mk rest.reverse ++ "av"
      | _ => cut
    stem ++ "ya"
  | .aN => String.mk (strengthenA cut.toList) ++ "a"
  | .matup => w ++ "vat"
  | .nya => String.mk (strengthenA rev.tail.reverse) ++ "ava"
  | .kha => cut ++ (if w = "pūrva" then "īṇa" else "īna")
  | .ina => cut ++ "iṇa"
  | .gha => cut ++ "iya"

/-- Source case of the paraphrase. The instrumental plural is distinguished
for pūrvaiḥ (predecessors) and adbhiḥ (waters). -/
inductive Source where
  | genitive | accusative | instrumentalPlural | instrumentalSingular | other
  deriving DecidableEq, Repr

inductive Sense where
  | share | activity | meansOfSlaying | praise | property (magic : Bool)
  | made | prepared | equal | deserves
  deriving DecidableEq, Repr

/-- Case and sense are checked independently of the base. In particular,
māyā is a special kind of property, so its exception displaces the default. -/
def choose (u : Usage) (k : Source) (w : String) (s : Sense) : List Affix :=
  if u = .vedicName then
    match s with
    | .share | .activity =>
      if k = .genitive ∧ w = "dūta" then [.yat] else []
    | .meansOfSlaying =>
      if k = .genitive ∧ w ∈ ["rakṣas", "yātu"] then [.yat] else []
    | .praise =>
      if k = .genitive ∧ w ∈ ["revatī", "jagatī", "haviṣyā"] then [.yat] else []
    | .property magic =>
      if k = .genitive ∧ w = "asura" then [if magic then .aN else .yat] else []
    | .made =>
      if k = .instrumentalPlural ∧ w = "pūrva" then [.ina, .ya, .kha] else []
    | .prepared =>
      if k = .instrumentalPlural ∧ w = "ap" then [.yat] else []
    | .equal =>
      if k = .instrumentalSingular ∧ w = "sahasra" then [.gha] else []
    | .deserves =>
      if k = .accusative ∧ w = "soma" then [.ya] else []
  else []

def stems (k : Source) (w : String) (s : Sense) : List String :=
  (choose .vedicName k w s).map (render w)

theorem outside_scope (k : Source) (w : String) (s : Sense) :
    choose .elsewhere k w s = [] := by simp [choose]

private theorem guardedChoice (a : Affix) (p : Prop) [Decidable p] (xs : List Affix) :
    a ∈ (if p then xs else []) ↔ p ∧ a ∈ xs := by
  split <;> simp_all

-- coverage: 4.4.120 | messenger | Share and action coincide for genitive dūta with the same case and lemma restrictions.
theorem messenger (k : Source) (w : String) :
    choose .vedicName k w .share = choose .vedicName k w .activity ∧
    (.yat ∈ choose .vedicName k w .activity ↔ k = .genitive ∧ w = "dūta") ∧
    stems .genitive "dūta" .share = ["dūtya"] := by
  refine ⟨rfl, ?_, by decide⟩
  simp [choose, guardedChoice]

-- coverage: 4.4.121 | slaying | Genitive rakṣas and yātu yield two distinct pre-feminine stems for an instrument of slaying.
theorem slaying (k : Source) (w : String) :
    (.yat ∈ choose .vedicName k w .meansOfSlaying ↔
      k = .genitive ∧ (w = "rakṣas" ∨ w = "yātu")) ∧
    stems .genitive "rakṣas" .meansOfSlaying = ["rakṣasya"] ∧
    stems .genitive "yātu" .meansOfSlaying = ["yātavya"] := by
  refine ⟨?_, by decide⟩
  simp [choose, guardedChoice]

-- coverage: 4.4.122 | praise | Praise admits three genitive lemmas, with simplified y in haviṣya.
theorem praise (k : Source) (w : String) :
    (.yat ∈ choose .vedicName k w .praise ↔
      k = .genitive ∧ (w = "revatī" ∨ w = "jagatī" ∨ w = "haviṣyā")) ∧
    ["revatī", "jagatī", "haviṣyā"].flatMap (fun x => stems .genitive x .praise) =
      ["revatya", "jagatya", "haviṣya"] := by
  refine ⟨?_, by decide⟩
  simp [choose, guardedChoice]

-- coverage: 4.4.123 | asuraProperty | Yat for ordinary property is excluded for māyā.
theorem asuraProperty (magic : Bool) :
    (.yat ∈ choose .vedicName .genitive "asura" (.property magic) ↔ magic = false) ∧
    stems .genitive "asura" (.property false) = ["asurya"] := by
  cases magic <;> decide

-- coverage: 4.4.124 | asuraMagic | The māyā subtype alone replaces yat by aṇ for genitive asura.
theorem asuraMagic (magic : Bool) :
    (.aN ∈ choose .vedicName .genitive "asura" (.property magic) ↔ magic = true) ∧
    stems .genitive "asura" (.property true) = ["āsura"] := by
  cases magic <;> decide

/-! ## The laying mantra

A single lemma has been selected for the intended description (iti), but
membership in the mantra is checked. The list of words is unrestricted.
The input is a nominative-supported stem and its inner suffix stack. An
output stack contains the newly assigned suffix after luk of the old matup.
-/

inductive Medium where
  | layingMantra | invocation | hand
  deriving DecidableEq, Repr

structure Stem where
  lemma : String
  affixes : List Affix
  deriving DecidableEq, Repr

def lay (u : Usage) (bricks : Bool) (medium : Medium)
    (words : List String) (x : Stem) : Option Stem :=
  if u = .vedicName ∧ bricks = true ∧ medium = .layingMantra ∧
      x.affixes = [.matup] ∧ x.lemma ∈ words then
    let outer : Affix :=
      if x.lemma = "aśvin" then .aN
      else if x.lemma = "mūrdhan" ∧ "vayas" ∈ words then .matup
      else .yat
    some { x with affixes := x.affixes.dropLast ++ [outer] }
  else none

-- coverage: 4.4.125 | layingConditions | A selected matup stem must occur in a brick-laying mantra, and the inner matup is deleted.
theorem layingConditions (u : Usage) (b : Bool) (m : Medium)
    (ws : List String) (x : Stem) :
    (lay u b m ws x ≠ none ↔
      u = .vedicName ∧ b = true ∧ m = .layingMantra ∧
      x.affixes = [.matup] ∧ x.lemma ∈ ws) ∧
    lay .vedicName true .layingMantra ["varcas"] ⟨"varcas", [.matup]⟩ =
      some ⟨"varcas", [.yat]⟩ := by
  refine ⟨?_, by decide⟩
  unfold lay
  split <;> simp_all

/-- Generic result for an eligible ordinary selection. This holds even if
other words in the same mantra would receive exceptional suffixes. -/
theorem ordinaryLaying (ws : List String) (w : String) (hw : w ∈ ws)
    (ha : w ≠ "aśvin") (hm : w ≠ "mūrdhan") :
    lay .vedicName true .layingMantra ws ⟨w, [.matup]⟩ = some ⟨w, [.yat]⟩ := by
  simp [lay, hw, ha, hm]

-- coverage: 4.4.126 | ashvin | Whenever the selected aśvin occurs, aṇ displaces yat after matup deletion.
theorem ashvin (ws : List String) (h : "aśvin" ∈ ws) :
    lay .vedicName true .layingMantra ws ⟨"aśvin", [.matup]⟩ =
      some ⟨"aśvin", [.aN]⟩ := by
  simp [lay, h]

-- coverage: 4.4.127 | murdhan | With mūrdhan selected, co-occurrence of vayas controls the new matup versus yat.
theorem murdhan (ws : List String) (h : "mūrdhan" ∈ ws) :
    lay .vedicName true .layingMantra ws ⟨"mūrdhan", [.matup]⟩ =
      some ⟨"mūrdhan", [if "vayas" ∈ ws then .matup else .yat]⟩ := by
  simp [lay, h, show "mūrdhan" ≠ "aśvin" by decide]

/-- Only a single surviving suffix can be rendered. -/
def brickStem (ws : List String) (w : String) : Option String :=
  match lay .vedicName true .layingMantra ws ⟨w, [.matup]⟩ with
  | some ⟨lemma, [a]⟩ => some (render lemma a)
  | _ => none

theorem distinctBrickStems :
    brickStem ["varcas"] "varcas" = some "varcasya" ∧
    brickStem ["aśvin"] "aśvin" = some "āśvina" ∧
    brickStem ["mūrdhan", "vayas"] "mūrdhan" = some "mūrdhanvat" ∧
    brickStem ["mūrdhan", "vayas"] "vayas" = some "vayasya" ∧
    brickStem ["mūrdhan"] "vayas" = none := by decide

example : lay .vedicName true .invocation ["varcas"] ⟨"varcas", [.matup]⟩ = none ∧
    lay .vedicName true .layingMantra ["varcas"] ⟨"varcas", []⟩ = none ∧
    lay .vedicName false .layingMantra ["varcas"] ⟨"varcas", [.matup]⟩ = none ∧
    lay .vedicName true .layingMantra ["mūrdhan"] ⟨"mūrdhan", [.matup]⟩ =
      some ⟨"mūrdhan", [.yat]⟩ := by decide

/-! ## Possession and composition

In the possessive paraphrase a nominative base names what is present.
Month, body and day are the things described. For 128–129 we restrict
lexical choices to examples and omit supplemental alternatives such as luk.
For 131–132 we model the two-member compounds and the explicit yal and kha
options only, leaving aside the Kāśikā's additional reading of ca as yat.
-/

inductive Referent where
  | month | body | day | other
  deriving DecidableEq, Repr

def possess (u : Usage) (parts : List String) (r : Referent) : List Affix :=
  if u = .vedicName then
    match parts with
    | [w] =>
      if w = "sahasra" then [.gha]
      else if (r = .month ∧ w ∈ ["nabhas", "sahas", "tapas", "madhu"]) ∨
              (r = .body ∧ w ∈ ["ojas", "rakṣas", "madhu"]) then
        [.yat] ++ (if w = "madhu" then [.nya] else [])
      else if r = .day ∧ w = "ojas" then [.yat, .kha]
      else []
    | [first, last] =>
      if first ∈ ["veśas", "yaśas"] ∧ last = "bhaga" then [.yal, .kha] else []
    | _ => []
  else []

-- coverage: 4.4.128 | namedPossessor | In sample possessive paraphrases nabhas names a month and rakṣas a body.
theorem namedPossessor (r : Referent) :
    (.yat ∈ possess .vedicName ["nabhas"] r ↔ r = .month) ∧
    (.yat ∈ possess .vedicName ["rakṣas"] r ↔ r = .body) := by
  cases r <;> decide

-- coverage: 4.4.129 | twoHoneyForms | Madhu adds ña to yat for month and body, excluding supplemental luk.
theorem twoHoneyForms (r : Referent) :
    (possess .vedicName ["madhu"] r).map (render "madhu") =
      if r = .month ∨ r = .body then ["madhavya", "mādhava"] else [] := by
  cases r <;> decide

-- coverage: 4.4.130 | dayVersusBody | Ojas adds kha for a day while a body receives only yat in this fragment.
theorem dayVersusBody (r : Referent) :
    (.kha ∈ possess .vedicName ["ojas"] r ↔ r = .day) ∧
    (possess .vedicName ["ojas"] .day).map (render "ojas") = ["ojasya", "ojasīna"] ∧
    possess .vedicName ["ojas"] .body = [.yat] := by
  cases r <;> decide

-- coverage: 4.4.131 | bhagaBoundaries | Both ends of a two-member possessive compound constrain yal.
theorem bhagaBoundaries (x y : String) (r : Referent) :
    .yal ∈ possess .vedicName [x, y] r ↔
      (x = "veśas" ∨ x = "yaśas") ∧ y = "bhaga" := by
  simp [possess, guardedChoice]

-- coverage: 4.4.132 | bothCompounds | Kha and yal apply to the same compounds without pairing each suffix to just one initial member.
theorem bothCompounds (x y : String) (r : Referent) :
    .kha ∈ possess .vedicName [x, y] r ↔ .yal ∈ possess .vedicName [x, y] r := by
  simp [possess, guardedChoice]

/-- For the two licensed -as + bhaga compounds, apply -o before bh-. -/
def bhagaStems (x : String) : List String :=
  let base := String.mk ((x.toList.reverse.drop 2).reverse) ++ "obhaga"
  (possess .vedicName [x, "bhaga"] .other).map (render base)

theorem fourCompoundStems :
    bhagaStems "veśas" = ["veśobhagya", "veśobhagīna"] ∧
    bhagaStems "yaśas" = ["yaśobhagya", "yaśobhagīna"] ∧
    bhagaStems "ojas" = [] ∧
    possess .vedicName ["yaśas", "ojas"] .other = [] := by decide

-- coverage: 4.4.133 | predecessors | Plural instrumental pūrva in the made-by relation retains kha alongside ina and ya.
theorem predecessors (k : Source) :
    stems k "pūrva" .made =
      if k = .instrumentalPlural then ["pūrviṇa", "pūrvya", "pūrvīṇa"] else [] := by
  cases k <;> decide

-- coverage: 4.4.134 | preparedInWater | Instrumental plural ap yields apya for preparation, excluding the preceding made-by sense.
theorem preparedInWater (k : Source) :
    stems k "ap" .prepared = (if k = .instrumentalPlural then ["apya"] else []) ∧
    stems k "ap" .made = [] := by
  cases k <;> decide

-- coverage: 4.4.135 | equalThousand | Sahasra in the instrumental singular yields sahasriya in the equality paraphrase.
theorem equalThousand (k : Source) :
    stems k "sahasra" .equal =
      if k = .instrumentalSingular then ["sahasriya"] else [] := by
  cases k <;> decide

-- coverage: 4.4.136 | possessingThousand | Possessive sahasra inherits the gha of comparison without a month or body restriction.
theorem possessingThousand (r : Referent) :
    possess .vedicName ["sahasra"] r = choose .vedicName .instrumentalSingular "sahasra" .equal ∧
    (possess .vedicName ["sahasra"] r).map (render "sahasra") = ["sahasriya"] := by
  cases r <;> decide

/-- The "made of" subcase of mayaṭ. Its appropriate source construction
is presupposed, since it need not be the accusative used with arhati. -/
def composedOf (u : Usage) (w : String) : List Affix :=
  if u = .vedicName then
    if w = "soma" then [.ya] else if w = "madhu" then [.yat] else []
  else []

-- coverage: 4.4.137 | deservesSoma | Accusative soma selects ya for deserving and no other base passes in this subcase.
theorem deservesSoma (k : Source) (w : String) :
    (.ya ∈ choose .vedicName k w .deserves ↔ k = .accusative ∧ w = "soma") ∧
    stems .accusative "soma" .deserves = ["somya"] := by
  refine ⟨?_, by decide⟩
  simp [choose, guardedChoice]

-- coverage: 4.4.138 | somaExtension | The composition sense retains ya for soma without extending the deserving sense to madhu.
theorem somaExtension (w : String) :
    .ya ∈ composedOf .vedicName w ↔ .ya ∈ choose .vedicName .accusative w .deserves := by
  by_cases h : w = "soma" <;> by_cases j : w = "madhu" <;> simp [composedOf, choose, h, j, show "madhu" ≠ "soma" by decide]

-- coverage: 4.4.139 | honeyComposition | Made-of madhu returns to yat, excluding both soma's ya and possessive ña.
theorem honeyComposition :
    composedOf .vedicName "madhu" = [.yat] ∧
    (composedOf .vedicName "madhu").map (render "madhu") = ["madhavya"] ∧
    .nya ∈ possess .vedicName ["madhu"] .body ∧
    choose .vedicName .accusative "madhu" .deserves = [] := by decide

end Panini.Batch.B094
