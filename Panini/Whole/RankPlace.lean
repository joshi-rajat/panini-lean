import Panini.Whole.PlaceNames
import Panini.Certified.Schools
import Panini.Certified.Quantity
import Panini.Certified.RootChanges

/-!
# Which place prescription survives, and which ending disappears?

An analysed nominal occurrence supports a fresh residual relation with
a supplied case requirement. We check that requirement on the actual
suP triplet, and its number against the independently supplied lexical
number inventory. The competing prescriptions see the same occurrence,
parsed SLP1 word, region, computed vṛddha and intended referent.
The result keeps the marked taddhita. It is the *internal suP* that
undergoes luk in the new prātipadika. No affix of the name-making
domain before śeṣe is erased here.

Readings in the numbering of Certified.RegionalNames, following the
Kāśikā and Nyāsa, particularly the following interactions.
* The two neutral counterexamples at 128 disambiguate the katryādi
  entry in 95. The evaluation concerns the derivative. For araṇya the
  supplementary ṇa is the background, also allowed for dung.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.128.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.129.htm
* Exclusive territorial plurality and the Kuru overlap, Kacchādi
  displacing even u-final ṭhañ, and the Sālva restriction and extensions.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.130.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.133.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.135.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.136.htm
* Garta with the border exception of 124–125, the eastern kaṭa
  opening, the primary reading of 141 over penultimate k, the pinned
  hṛda of 142, parvata alternatives and the Bhāradvāja region.
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.141.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.144.htm
  https://akshara.ru/sutraani/4/2/142
* Containment, as distinct from mere adjacency.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.46.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm

Scope is the derivative branch for place uses only. Lexical identity,
true compound constituents, name status of the source, region and
target are upstream analyses. As in PlaceNames the first vowel and
eastern criterion exhaust the applicable grounds for vṛddha. We take
non-Vāhīka readings, no other competing affix or aluk prescription,
and only the documented overlaps. In particular exclude territorial
Madra/Vṛji (131), gahādi (138), non-place rājan (140), animal raṅku,
independent regional overrides outside this family, and later
sense-specific exceptions. The genitive and other case requirements
are inputs from the meaning analysis. No external inflection, marker
loss, stem grading, accent or surface realization is inferred.
-/

namespace Panini.Whole.RankPlace

open Panini.Certified Panini.Certified.RegionalNames
open Panini.Batch Panini.Grammar

structure Request where
  frame : Associations.Frame
  required : OriginSense.Vibhakti := .gen
  intended : Nat := 1
  index : List RegionalDerivation.Entry := []
  locality : Locality := .other
  eastern : Bool := false
  bharadvaja : Bool := false
  proper : Bool := false
  numbers : List Number := [.singular,.dual,.plural]
  member : Option String := none
  target : Target := .other
  assessment : Assessment := .neutral

def Request.word (q : Request) := q.frame.source

def earlier (q : Request) : PlaceNames.Request :=
  {frame := {stem := q.word.stem, source := q.word.token, head := q.frame.focus,
             role := q.required, relation := .remaining q.required,
             order := q.frame.arguments, links := q.frame.dependencies},
   reading := .place q.eastern, intended := q.intended, index := q.index}

def facts (q : Request) (v : Bool) : Facts :=
  {vrddha := v, locality := q.locality, eastern := q.eastern,
   bharadvaja := q.bharadvaja, numbers := q.numbers, finalMember := q.member,
   target := q.target, assessment := q.assessment}

def number (i : B018.Sup) : Number :=
  match B018.numberAt i.val with
  | .eka => .singular
  | .dvi => .dual
  | .bahu => .plural

def hasUse (q : Request) : Bool :=
  match q.word.ending with
  | .sup i => q.numbers.contains (number i)
  | _ => false

def Supported (q : Request) :=
  Associations.Related q.frame (Schools.caseRow q.required) ∧ q.locality ≠ .none ∧
    ∃ i, q.word.ending = .sup i ∧ number i ∈ q.numbers

def support (q : Request) :=
  Associations.linked q.frame (Schools.caseRow q.required) &&
    q.locality != .none && hasUse q

theorem support_iff (q : Request) : support q = true ↔ Supported q := by
  cases e : q.word.ending <;>
    simp [support, Supported, Associations.linked_iff, hasUse, e, and_assoc]

def Ready (q : Request) (xs : B163.Stem) :=
  Supported q ∧ PlaceNames.Ready (earlier q) xs

def ask (q : Request) (v : Bool) (p : Selection) (t : String) :=
  choose p ⟨(earlier q).frame, facts q v, q.word.token, q.word.stem, .grant t⟩

private theorem asked {n : String} {p : Selection} {l : String → Facts → String → Prop}
    (h : RuleExact n (choose p) (Accepts l)) {q : Request}
    (r : OriginSense.Residual (earlier q).frame) (v : Bool) (t : String) :
    ask q v p t = true ↔ l q.word.stem (facts q v) t := by
  rw [ask, h.iff_spec]
  simp only [Accepts, Law, r, true_and, Act.grant.injEq, exists_eq_left']
  simp [earlier]

/-- Only the proper-name homonym of nagara is projected into katryādi. -/
def city (q : Request) :=
  q.proper && q.word.stem == "nagara" &&
    Schools.run Schools.residual Schools.katri
      ⟨q.frame, {sense := .remaining q.required, name := q.proper},
        q.word.token, q.word.stem, .add "ḍhakañ"⟩

def Named (q : Request) := q.proper = true ∧ q.word.stem = "nagara"

theorem city_iff {q : Request} (s : Supported q) : city q = true ↔ Named q := by
  rw [city, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, Schools.exactKatri.iff_spec]
  refine and_iff_left_of_imp ?_
  rintro ⟨_,hn⟩
  have he : q.frame.source.stem = "nagara" := hn
  exact ⟨s.1, (Schools.residual.check _).mp rfl, rfl, rfl, by simp [he]⟩

/-! A group of proposals wins only if no stronger group can supply
*any* suffix. A prohibition on one mark is insufficient to re-open
the fallback for a different mark. -/

def prefer (first next : List String) : List String :=
  if first.isEmpty then next else first

def Above (P Q : String → Prop) (t : String) :=
  P t ∨ ((∀ u, ¬ P u) ∧ Q t)

theorem prefer_iff {a b : List String} {P Q : String → Prop}
    (h : ∀ t, t ∈ a ↔ P t) (k : ∀ t, t ∈ b ↔ Q t) (t : String) :
    t ∈ prefer a b ↔ Above P Q t := by
  simp only [Above, ← h, ← k]
  cases a with
  | nil => simp [prefer]
  | cons x xs =>
    have no : ¬ (∀ u, u ∉ x :: xs) := fun bad => bad x (by simp)
    simp only [no, false_and, or_false]
    rfl

def Limited (a : List String) := a.Nodup ∧ a.length ≤ 3

private theorem narrower {a b : List String} (h : Limited a) (k : Limited b) :
    Limited (prefer a b) := by
  unfold prefer
  split <;> assumption

private theorem small (a : List String) (p : String → Bool) (h : Limited a) :
    Limited (a.filter p) :=
  ⟨List.Nodup.sublist List.filter_sublist h.1, Nat.le_trans (List.length_filter_le _ _) h.2⟩

private theorem filtered {a : List String} {p : String → Bool} {P : String → Prop}
    (ok : ∀ t, p t = true ↔ P t) (all : ∀ t, P t → t ∈ a) (t : String) :
    t ∈ a.filter p ↔ P t := by
  rw [List.mem_filter, ok, and_iff_right_of_imp (all t)]

def polity (q : Request) (v : Bool) (t : String) :=
  ask q v country t || ask q v plurals t

def Country (q : Request) (v : Bool) (t : String) :=
  let a := facts q v
  (a.vrddha = true ∧ Territory a ∧ t = "vuñ") ∨
  (Territory a ∧ OnlyPlural a ∧ t = "vuñ")

theorem polity_iff {q : Request} (r : OriginSense.Residual (earlier q).frame)
    (v : Bool) (t : String) : polity q v t = true ↔ Country q v t := by
  simp only [polity, Country, Bool.or_eq_true, asked exactCountry r, asked exactPlural r]

def late (q : Request) (v : Bool) (t : String) :=
  (ask q v garta t && !(q.locality == .borderTerritory && polity q v "vuñ")) ||
    ask q v kata t || ask q v aka t || ask q v (five .pinned) t ||
    ask q v mountain t || ask q v nonhuman t || ask q v bharadvaja t

def Late (q : Request) (v : Bool) (t : String) :=
  let a := facts q v
  let k := q.word.stem
  ((Place a ∧ a.finalMember = some "garta" ∧ t = "cha") ∧
    ¬ (q.locality = .borderTerritory ∧ Country q v "vuñ")) ∨
  (Place a ∧ a.eastern = true ∧ (∃ r, "kawa".toList ++ r = k.toList) ∧ t = "cha") ∨
  (Elevated a ∧ (TailOf k "aka" ∨ TailOf k "ika" ∨ Penult k 'K') ∧ t = "cha") ∨
  Five "hfda" a t ∨
  (k = "parvata" ∧ t = "cha") ∨
  (¬ Human a.target ∧ k = "parvata" ∧ (t = "cha" ∨ t = "aṇ")) ∨
  (Place a ∧ a.bharadvaja = true ∧ (k = "kfkaRa" ∨ k = "parRa") ∧ t = "cha")

private theorem negative (b : Bool) : (!b) = true ↔ ¬ b = true := by
  cases b <;> decide

theorem late_iff {q : Request} (r : OriginSense.Residual (earlier q).frame)
    (v : Bool) (t : String) :
    t ∈ ["cha","aṇ"].filter (late q v) ↔ Late q v t := by
  refine filtered (fun u => ?_) (fun u h => ?_) t
  · simp only [late, Late, Bool.or_eq_true, Bool.and_eq_true, negative, beq_iff_eq,
      polity_iff r, asked exactGarta r, asked exactKata r, asked exactAka r,
      asked exactFive r, asked exactMountain r, asked exactNonhuman r,
      asked exactBharadvaja r, or_assoc]
  · simp only [Late, Five] at h
    rcases h with ⟨⟨_,_,e⟩,_⟩ | ⟨_,_,_,e⟩ | ⟨_,_,e⟩ | ⟨_,_,e⟩ | ⟨_,e⟩ |
      ⟨_,_,e⟩ | ⟨_,_,_,e⟩ <;> simp [e]

def tailored (q : Request) (v : Bool) (t : String) :=
  ask q v nagara t || ask q v forest t || ask q v relaxed t ||
    ask q v infantry t || ask q v products t

def Tailored (q : Request) (v : Bool) (t : String) :=
  let a := facts q v
  let k := q.word.stem
  (k = "nagara" ∧ (a.assessment = .contempt ∨ a.assessment = .proficiency) ∧ t = "vuñ") ∨
  (k = "araRya" ∧ (Human a.target ∨ a.target = .path ∨ a.target = .chapter ∨
    a.target = .maxim ∨ a.target = .recreation ∨ a.target = .elephant) ∧ t = "vuñ") ∨
  (k = "araRya" ∧ a.target = .dung ∧ (t = "vuñ" ∨ t = "ṇa")) ∨
  (Territory a ∧ OnlyPlural a ∧ (k = "kuru" ∨ k = "yuganDara") ∧
    (t = "vuñ" ∨ (t = "aṇ" ∧ ¬ (k = "kuru" ∧ Personal a.target)))) ∨
  (k = "sAlva" ∧ Place a ∧ (((a.target = .person ∨ a.target = .humanAttribute) ∧ t = "vuñ") ∨
    (a.target = .footSoldier ∧ t = "aṇ"))) ∨
  (k = "sAlva" ∧ Place a ∧ (a.target = .bovine ∨ a.target = .gruel) ∧ t = "vuñ")

theorem tailored_iff {q : Request} (r : OriginSense.Residual (earlier q).frame)
    (v : Bool) (t : String) :
    t ∈ ["vuñ","aṇ","ṇa"].filter (tailored q v) ↔ Tailored q v t := by
  refine filtered (fun u => ?_) (fun u h => ?_) t
  · simp only [tailored, Tailored, Bool.or_eq_true, asked exactNagara r, asked exactForest r,
      asked exactRelaxed r, asked exactInfantry r, asked exactProducts r, or_assoc]
  · simp only [Tailored] at h
    simp only [List.mem_cons, List.mem_singleton]
    rcases h with ⟨_,_,e⟩ | ⟨_,_,e⟩ | ⟨_,_,e | e⟩ | ⟨_,_,_,e | ⟨e,_⟩⟩ |
      ⟨_,_,⟨_,e⟩ | ⟨_,e⟩⟩ | ⟨_,_,_,e⟩ <;> simp [e]

def namedOrForest (q : Request) :=
  pick (city q) ["ḍhakañ"] ++ pick (q.word.stem == "araRya") ["ṇa"]

def Background (q : Request) (t : String) :=
  (Named q ∧ t = "ḍhakañ") ∨ (q.word.stem = "araRya" ∧ t = "ṇa")

theorem background_iff {q : Request} (s : Supported q) (t : String) :
    t ∈ namedOrForest q ↔ Background q t := by
  simp only [namedOrForest, Background, List.mem_append, pick_iff, city_iff s,
    List.mem_singleton, beq_iff_eq]

def humanOnly (q : Request) (v : Bool) :=
  pick (ask q v people "vuñ") ["vuñ"]

def generalPlace (q : Request) (v : Bool) :=
  pick (ask q v kPlace "aṇ" || ask q v kaccha "aṇ") ["aṇ"]

def PersonalPlace (q : Request) (v : Bool) (t : String) :=
  Regional q.word.stem (facts q v) ∧ Personal (facts q v).target ∧ t = "vuñ"

def PlaceAn (q : Request) (v : Bool) (t : String) :=
  ((Place (facts q v) ∧ Penult q.word.stem 'k') ∨ Regional q.word.stem (facts q v)) ∧ t = "aṇ"

theorem personal_iff {q : Request} (r : OriginSense.Residual (earlier q).frame)
    (v : Bool) (t : String) : t ∈ humanOnly q v ↔ PersonalPlace q v t := by
  simp only [humanOnly, pick_iff, List.mem_singleton, asked exactPeople r,
    PersonalPlace, and_true, and_assoc]

theorem an_iff {q : Request} (r : OriginSense.Residual (earlier q).frame)
    (v : Bool) (t : String) : t ∈ generalPlace q v ↔ PlaceAn q v t := by
  simp only [generalPlace, pick_iff, List.mem_singleton, Bool.or_eq_true,
    asked exactKPlace r, asked exactKaccha r, PlaceAn, and_true]

theorem country_iff {q : Request} (r : OriginSense.Residual (earlier q).frame)
    (v : Bool) (t : String) :
    t ∈ ["vuñ"].filter (polity q v) ↔ Country q v t := by
  apply filtered (polity_iff r v)
  intro u h
  rcases h with ⟨_,_,e⟩ | ⟨_,_,e⟩ <;> exact List.mem_singleton.mpr e

def rank (q : Request) (xs : B163.Stem) (v : Bool) :=
  prefer (["cha","aṇ"].filter (late q v)) <|
  prefer (["vuñ","aṇ","ṇa"].filter (tailored q v)) <|
  prefer (humanOnly q v) <|
  prefer (generalPlace q v) <|
  prefer (namedOrForest q) <|
  prefer (["vuñ"].filter (polity q v)) (PlaceNames.select (earlier q) xs v)

def Winner (q : Request) (xs : B163.Stem) (v : Bool) : String → Prop :=
  Above (Late q v) <| Above (Tailored q v) <| Above (PersonalPlace q v) <|
  Above (PlaceAn q v) <| Above (Background q) <|
  Above (Country q v) (PlaceNames.Winner (earlier q) xs v)

-- connects: Panini.Certified.Schools | Panini.Certified.RegionalNames | rank_iff | The proper-name reading of the city competes with assessment, personal and geographic restrictions on one case-supported source.
-- connects: Panini.Whole.PlaceNames | Panini.Certified.RegionalNames | rank_iff | An earlier place or default proposal survives precisely where stronger grounds leave its slot open.
theorem rank_iff {q : Request} {xs : B163.Stem} (h : Ready q xs) (v : Bool) (t : String) :
    t ∈ rank q xs v ↔ Winner q xs v t := by
  have r := h.2.2.1
  exact prefer_iff (late_iff r v) (prefer_iff (tailored_iff r v)
    (prefer_iff (personal_iff r v) (prefer_iff (an_iff r v)
      (prefer_iff (background_iff h.1) (prefer_iff (country_iff r v)
        (PlaceNames.select_iff r xs v)))))) t

private theorem kept {a b : List String} (h : b ≠ []) : prefer a b ≠ [] := by
  cases a <;> simp [prefer, h]

theorem available {q : Request} {xs : B163.Stem} (h : Ready q xs) (v : Bool) :
    rank q xs v ≠ [] := by
  unfold rank
  repeat apply kept
  exact PlaceNames.nonempty h.2.2.1 xs v

theorem limited (q : Request) (xs : B163.Stem) (v : Bool) : Limited (rank q xs v) := by
  unfold rank
  refine narrower (small _ _ ?_) (narrower (small _ _ ?_) (narrower ?_
    (narrower ?_ (narrower ?_ (narrower (small _ _ ?_)
      (PlaceNames.finite_choices (earlier q) xs v))))))
  · unfold Limited; decide
  · unfold Limited; decide
  · unfold humanOnly pick; split <;> simp [Limited]
  · unfold generalPlace pick; split <;> simp [Limited]
  · unfold namedOrForest pick
    split <;> split <;> simp [Limited]
  all_goals unfold Limited; decide

/-! The first pass retains the whole source word, including its
ending. Absence of an attached suffix represents the external word
in the independent second pass. -/

structure Pending where
  word : B018.Word
  suffix : Option String
  deriving DecidableEq

def parse (q : Request) : Option B163.Stem :=
  match Phonemes.readSLP? q.word.stem with
  | none => none
  | some xs => if support q && PlaceNames.gate (earlier q) xs then some xs else none

theorem parse_iff (q : Request) (xs : B163.Stem) : parse q = some xs ↔ Ready q xs := by
  unfold Ready
  rw [← PlaceNames.gate_iff, ← support_iff]
  change parse q = some xs ↔ support q = true ∧
    Phonemes.readSLP? q.word.stem = some xs ∧ PlaceNames.gate (earlier q) xs = true
  unfold parse
  cases Phonemes.readSLP? q.word.stem with
  | none => simp
  | some ys =>
    change (if support q && PlaceNames.gate (earlier q) ys then some ys else none) = some xs ↔ _
    split <;> rename_i e
    · simp only [Bool.and_eq_true] at e
      simp [e.1, e.2]
      exact fun h => h ▸ e.2
    · simp only [Bool.and_eq_true] at e
      simp only [reduceCtorEq, Option.some.injEq, false_iff]
      rintro ⟨s,rfl,g⟩
      exact e ⟨s,g⟩

def prepare (q : Request) : List (Bool × Pending) :=
  match parse q with
  | none => []
  | some xs =>
    let v := PlaceNames.mark (earlier q) xs
    (rank q xs v).map fun t => (v, ⟨q.word,some t⟩)

def Proposed (q : Request) (v : Bool) (m : Pending) :=
  ∃ xs t, Ready q xs ∧ (v = true ↔ PlaceNames.Vrddha (earlier q) xs) ∧
    Winner q xs v t ∧ m = ⟨q.word,some t⟩

theorem prepare_iff (q : Request) (v : Bool) (m : Pending) :
    (v,m) ∈ prepare q ↔ Proposed q v m := by
  constructor
  · intro h
    unfold prepare at h
    cases e : parse q with
    | none => simp [e] at h
    | some xs =>
      have s := (parse_iff q xs).mp e
      simp only [e,List.mem_map,Prod.mk.injEq] at h
      obtain ⟨t,ht,rfl,rfl⟩ := h
      exact ⟨xs,t,s,PlaceNames.mark_iff _ _,(rank_iff s _ _).mp ht,rfl⟩
  · rintro ⟨xs,t,h,g,w,rfl⟩
    have e := (parse_iff q xs).mpr h
    have ev : PlaceNames.mark (earlier q) xs = v :=
      Bool.eq_iff_iff.mpr ((PlaceNames.mark_iff _ _).trans g.symm)
    simp only [prepare,e,ev,List.mem_map]
    exact ⟨t,(rank_iff h _ _).mpr w,rfl⟩

def selection : Pass Request Bool Pending where
  accepts q := ∃ xs, Ready q xs
  allows := Proposed
  run := prepare
  checked := prepare_iff
  progress := by
    intro q
    constructor
    · rintro ⟨xs,h⟩
      let v := PlaceNames.mark (earlier q) xs
      obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ (available h v)
      exact ⟨v,⟨q.word,some t⟩,xs,t,h,PlaceNames.mark_iff _ _,(rank_iff h _ _).mp ht,rfl⟩
    · rintro ⟨_,_,xs,_,h,_⟩
      exact ⟨xs,h⟩

def expression (m : Pending) : Quantity.Expression :=
  ⟨⟨[],[]⟩,m.word.token, .terminal (if m.suffix.isSome then .taddhita else .other)⟩

def ending : B018.Affix → RootChanges.Suffix
  | .sup i =>
    .sup (match (B018.caseAt i).val with
      | 0 => .first | 1 => .second | 2 => .third | 3 => .fourth
      | 4 => .fifth | 5 => .sixth | _ => .seventh)
      (match number i with
      | .singular => .sg | .dual => .du | .plural => .pl)
  | _ => .other

def erase (m : Pending) (op : RootChanges.Operation) :=
  RootChanges.internalLuk
    ⟨ending m.word.ending,
      if Quantity.extended (expression m) then .pratipadika else .external, op⟩

theorem enclosed (m : Pending) :
    Quantity.extended (expression m) = true ↔ ∃ t, m.suffix = some t := by
  rw [Quantity.exactExtendedStem.iff_spec]
  cases e : m.suffix <;> simp [expression,e,Quantity.stem,Quantity.denoting]

-- connects: Panini.Certified.Quantity | Panini.Certified.RootChanges | erase_iff | Only the ending contained in the newly suffix-final nominal base qualifies for internal suP loss.
theorem erase_iff (m : Pending) (op : RootChanges.Operation) :
    erase m op = true ↔
      (∃ i, m.word.ending = .sup i) ∧ (∃ t, m.suffix = some t) ∧ op = .luk := by
  rw [erase, RootChanges.exactInternal.iff_spec, ← enclosed]
  cases h : Quantity.extended (expression m) <;> cases e : m.word.ending <;>
    simp [RootChanges.internalSpec,h,e,ending]

theorem external (w : B018.Word) (op : RootChanges.Operation) :
    erase ⟨w,none⟩ op = false := by
  simp [← Bool.not_eq_true, erase_iff]

abbrev Output := PlaceNames.Attachment

def attach (w : B018.Word) (t : String) : Output := (w.token,w.stem,t)

def close (m : Pending) : List (RootChanges.Operation × Output) :=
  match m.suffix with
  | none => []
  | some t => if erase m .luk then [(.luk,attach m.word t)] else []

def Closed (m : Pending) (op : RootChanges.Operation) (out : Output) :=
  ∃ i t, m.word.ending = .sup i ∧ m.suffix = some t ∧ op = .luk ∧ out = attach m.word t

theorem close_iff (m : Pending) (op : RootChanges.Operation) (out : Output) :
    (op,out) ∈ close m ↔ Closed m op out := by
  cases e : m.suffix with
  | none => simp [close,e,Closed]
  | some t =>
    by_cases h : ∃ i, m.word.ending = .sup i
    · have a := (erase_iff m .luk).mpr ⟨h,⟨t,e⟩,rfl⟩
      simp [close,e,a,Closed, exists_and_right,h]
    · have a : erase m .luk = false := by simp [← Bool.not_eq_true, erase_iff,h]
      simp [close,e,a,Closed, exists_and_right,h]

def closure : Pass Pending RootChanges.Operation Output where
  accepts m := (∃ i, m.word.ending = .sup i) ∧ ∃ t, m.suffix = some t
  allows := Closed
  run := close
  checked := close_iff
  progress := by
    intro m
    constructor
    · rintro ⟨⟨i,h⟩,t,g⟩
      exact ⟨.luk,attach m.word t,i,t,h,g,rfl,rfl⟩
    · rintro ⟨_,_,i,t,h,g,_⟩
      exact ⟨⟨i,h⟩,t,g⟩

theorem feeds : selection.Feeds closure := by
  rintro q v m ⟨xs,t,h,_,_,rfl⟩
  obtain ⟨i,e,_⟩ := h.1.2.2
  exact ⟨⟨i,e⟩,t,rfl⟩

def pipeline := selection.chain closure feeds
def derive (q : Request) : List Output := pipeline.outputs q

def Licenses (q : Request) (out : Output) :=
  ∃ xs v, Ready q xs ∧ (v = true ↔ PlaceNames.Vrddha (earlier q) xs) ∧
    out.1 = q.word.token ∧ out.2.1 = q.word.stem ∧ Winner q xs v out.2.2

-- connects: Panini.Certified.RegionalNames | Panini.Certified.RootChanges | derive_iff | Every surviving suffix continues past loss of exactly its own source inflection, with the original token and spelling preserved.
theorem derive_iff (q : Request) (out : Output) :
    out ∈ derive q ↔ Licenses q out := by
  rw [derive,Pass.realizes]
  change (∃ path : Bool × Pending × RootChanges.Operation,
    Proposed q path.1 path.2.1 ∧ Closed path.2.1 path.2.2 out) ↔ _
  constructor
  · rintro ⟨⟨v,m,op⟩,h,g⟩
    change Proposed q v m at h
    change Closed m op out at g
    obtain ⟨xs,t,s,b,w,rfl⟩ := h
    obtain ⟨_,u,_,e,_,rfl⟩ := g
    have et : t = u := Option.some.inj e
    subst u
    exact ⟨xs,v,s,b,rfl,rfl,w⟩
  · obtain ⟨n,k,t⟩ := out
    rintro ⟨xs,v,s,b,rfl,rfl,w⟩
    obtain ⟨i,e,_⟩ := s.1.2.2
    exact ⟨(v,⟨q.word,some t⟩,.luk),⟨xs,t,s,b,w,rfl⟩,i,t,e,rfl,rfl,rfl⟩

/-- Read back the lexical and evaluative distinction from an output.
The unrestricted caller can supply independent competing geographical
facts. The absence of such winners is recovered as well. -/
theorem recoverCity (q : Request) (xs : B163.Stem) (v : Bool) :
    Winner q xs v "ḍhakañ" ↔ Named q ∧ q.assessment = .neutral ∧
    ∀ t, ¬ (Late q v t ∨ PersonalPlace q v t ∨ PlaceAn q v t) := by
  constructor
  · rintro (l | ⟨nl,h⟩)
    · simp [Late,Five] at l
    rcases h with a | ⟨na,h⟩
    · simp [Tailored] at a
    rcases h with p | ⟨np,h⟩
    · simp [PersonalPlace] at p
    rcases h with g | ⟨ng,h⟩
    · simp [PlaceAn] at g
    have named : Named q := by
      rcases h with b | ⟨_,c | ⟨_,f⟩⟩
      · simpa [Background] using b
      · simp [Country] at c
      · rcases f with (⟨_,bad⟩ | u) | ⟨_,bad⟩
        · contradiction
        · have z := PlaceNames.within_alternatives u
          simp [PlaceNames.alternatives] at z
        · simp at bad
    have neu : q.assessment = .neutral := by
      cases e : q.assessment with
      | neutral => rfl
      | contempt => exact (na "vuñ" (.inl ⟨named.2,.inl e,rfl⟩)).elim
      | proficiency => exact (na "vuñ" (.inl ⟨named.2,.inr e,rfl⟩)).elim
    exact ⟨named, neu, fun t => not_or.mpr ⟨nl t,not_or.mpr ⟨np t,ng t⟩⟩⟩
  · rintro ⟨named,neu,clear⟩
    refine .inr ⟨fun t l => clear t (.inl l),.inr ⟨?_,.inr ⟨fun t p =>
      clear t (.inr (.inl p)),.inr ⟨fun t g => clear t (.inr (.inr g)),
      .inl (.inl ⟨named,rfl⟩)⟩⟩⟩⟩
    intro t
    simp [Tailored,named.2,facts,neu]

-- connects: Panini.Certified.Schools | Panini.Certified.RegionalNames | named_iff | Read the marked ḍhakañ output back to a neutral proper-name interpretation and the absence of stronger geographic competitors.
theorem named_iff (q : Request) :
    attach q.word "ḍhakañ" ∈ derive q ↔
      ∃ xs v, Ready q xs ∧ (v = true ↔ PlaceNames.Vrddha (earlier q) xs) ∧
        Named q ∧ q.assessment = .neutral ∧
        ∀ t, ¬ (Late q v t ∨ PersonalPlace q v t ∨ PlaceAn q v t) := by
  simp only [derive_iff, Licenses, attach, true_and, recoverCity]

theorem progress (q : Request) : (∃ xs, Ready q xs) ↔ derive q ≠ [] := by
  change pipeline.accepts q ↔ (pipeline.run q).map Prod.snd ≠ []
  rw [pipeline.productive]
  simp

theorem results {q : Request} {xs : B163.Stem} (h : Ready q xs) :
    derive q = (rank q xs (PlaceNames.mark (earlier q) xs)).map (attach q.word) := by
  obtain ⟨i,e,_⟩ := h.1.2.2
  have step (t : String) : closure.outputs ⟨q.word,some t⟩ = [attach q.word t] := by
    have ok := (erase_iff ⟨q.word,some t⟩ .luk).mpr ⟨⟨i,e⟩,⟨t,rfl⟩,rfl⟩
    simp [Pass.outputs,closure,close,ok]
  rw [derive,pipeline,Pass.outputs_chain]
  change ((prepare q).map Prod.snd).flatMap closure.outputs = _
  simp only [prepare,(parse_iff q xs).mpr h,List.flatMap_map,Function.comp_def,step]
  induction rank q xs (PlaceNames.mark (earlier q) xs) <;> simp_all only
    [List.flatMap_nil,List.flatMap_cons,List.map_nil,List.map_cons,List.singleton_append]

/-- Two acyclic passes, six priority comparisons, structural scans of
finite strings and lists. No pass can increase the three-choice bound. -/
theorem bounded (q : Request) : (derive q).Nodup ∧ (derive q).length ≤ 3 := by
  by_cases h : ∃ xs, Ready q xs
  · obtain ⟨xs,s⟩ := h
    rw [results s, List.length_map]
    refine ⟨?_, (limited q xs _).2⟩
    simp only [List.Nodup, List.pairwise_map]
    apply List.Pairwise.imp _ (limited q xs _).1
    exact fun hn he => hn (congrArg (fun y : Output => y.2.2) he)
  · have e : derive q = [] := by simpa using mt (progress q).mpr h
    simp [e]

private def sample (k : String) (i : B018.Sup := 15) : Request :=
  {frame := ⟨⟨1,k,.sup i⟩,2,[1,2],[(1,2)]⟩}

private def land (k : String) : Request :=
  {sample k 17 with locality := .territory, numbers := [.plural]}

theorem cityContrast :
    let common := sample "nagara"
    let named := {common with proper := true}
    derive common = [(1,"nagara","aṇ")] ∧
    derive named = [(1,"nagara","ḍhakañ")] ∧
    derive {named with assessment := .contempt} = [(1,"nagara","vuñ")] ∧
    derive {common with assessment := .proficiency} = [(1,"nagara","vuñ")] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem fallbacks :
    let forestWord := sample "araRya"
    let mountainWord := sample "parvata"
    derive forestWord = [(1,"araRya","ṇa")] ∧
    derive {forestWord with target := .dung} = [(1,"araRya","vuñ"),(1,"araRya","ṇa")] ∧
    derive mountainWord = [(1,"parvata","cha"),(1,"parvata","aṇ")] ∧
    derive {mountainWord with target := .person} = [(1,"parvata","cha")] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem territorial :
    derive (land "kuru") = [(1,"kuru","vuñ"),(1,"kuru","aṇ")] ∧
    derive {land "kuru" with target := .humanAttribute} = [(1,"kuru","vuñ")] ∧
    derive {land "yuganDara" with target := .person} =
      [(1,"yuganDara","vuñ"),(1,"yuganDara","aṇ")] ∧
    derive {land "sAlva" with target := .footSoldier} = [(1,"sAlva","aṇ")] ∧
    derive {land "sAlva" with target := .gruel} = [(1,"sAlva","vuñ")] ∧
    derive {land "sinDu" with target := .footSoldier} = [(1,"sinDu","vuñ")] ∧
    derive (land "sinDu") = [(1,"sinDu","aṇ")] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem geographic :
    let border := {land "trigarta" with locality := .borderTerritory, member := some "garta"}
    derive border = [(1,"trigarta","vuñ")] ∧
    derive {border with locality := .borderVillage} = [(1,"trigarta","cha")] ∧
    derive (sample "ikzvAku") = [(1,"ikzvAku","aṇ")] ∧
    derive (sample "SAlmalika") = [(1,"SAlmalika","cha")] ∧
    derive {sample "kawanagara" with eastern := true} = [(1,"kawanagara","cha")] ∧
    derive (sample "kawanagara") = [(1,"kawanagara","aṇ")] ∧
    derive {sample "parRa" with bharadvaja := true} = [(1,"parRa","cha")] ∧
    derive (sample "parRa") = [(1,"parRa","aṇ")] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Check an actual pending word, the external word and the same
occurrence with an unsupported case, number, dependency or sense. -/
theorem controls :
    let q := sample "nagara"
    close ⟨q.word,some "aṇ"⟩ = [(.luk,1,"nagara","aṇ")] ∧
    close ⟨q.word,none⟩ = [] ∧
    derive {q with required := .loc} = [] ∧
    derive {q with numbers := [.plural]} = [] ∧
    derive {q with frame := {q.frame with dependencies := []}} = [] ∧
    derive {q with index := [(1,⟨1,92⟩)]} = [] ∧
    derive {q with locality := .none} = [] ∧
    derive (sample "naga!ra") = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.RankPlace
