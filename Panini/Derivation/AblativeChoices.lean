import Panini.Derivation.CaseRealization
import Panini.Batch.B110

/-!
# Which case choices can actually be distinguished?

For one analysed directional derivative, recover the case of a reference
noun. For a distance expression and an absolute, contrast independent and
agreeing pairs of inflections. For āyukta and kuśala, distinguish engagement
from a simple locus. We take unexpressed relations and ordinary short-a
masculine and neuter paradigms. The inputs are licensed stems, senses and
attachments. The pair renderer takes each stem body without final a.
Its two words are cited separately at pause, with both ablative singular
spellings. No external sandhi, accent or preferred word order is implied.

We follow the Kāśikā on 2.3.31–40, in particular its retention of the
genitive with enap, and the restriction of 38 to added disregard. We
assume a known action marking the time of another when calling the
absolute construction. A bare coincidence of events is insufficient.
The analysis of a participle and its compatibility with the participant
are inputs, as is the engagement reading of 40.

* https://sa.wikisource.org/wiki/काशिकावृत्तिः/द्वितीयोध्यायः
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.35.htm
* https://jyotisha.vedicreader.com/v/s/2.3.38
* https://prakrit.info/vrddhi/grammar/chapter-6/
-/

namespace Panini.Derivation.AblativeChoices

open Batch Grammar Integration
open B063 (Count Case)
open Paradigm (Gender)
open CaseRealization (middleRow)

/-! ## Direction and proximity

Only the intersection of B110's place adverbs with B025's four affix
classes is interpreted. Thus āti is absent from this projection, and
adhara lacks an entry in B025. The governor's source case and the case
of its dependent are two different inputs. -/

def lemma : B110.Axis → String
  | .dakshina => "दक्षिण"
  | .uttara => "उत्तर"
  | .adhara => "अधर"

def classOf : B110.Ending → Option B025.Ending
  | .aac => some .ac
  | .aahi => some .ahi
  | .enap => some .enap
  | .atasuc => some .atasuc
  | _ => none

def rows (a : B110.Axis) (e : B110.Ending) : List Case :=
  match classOf e with
  | none => []
  | some k => (B025.dependentCases (.derived (lemma a) k)).map middleRow

def directional (a : B110.Axis) (c : B110.SourceCase) (d : B110.Distance) :
    List (B110.Piece × Case) :=
  (B110.directionals (.axis a) c .place d .ordinary).flatMap fun p =>
    (rows a p.suffix).map (p, ·)

def enap (a : B110.Axis) : B110.Piece := ⟨a.base, .enap⟩

def near (a : B110.Axis) (c : B110.SourceCase) (d : B110.Distance) : Prop :=
  a ≠ .adhara ∧ (c = .nom ∨ c = .loc) ∧ d = .near

instance (a : B110.Axis) (c : B110.SourceCase) (d : B110.Distance) :
    Decidable (near a c d) := by unfold near; infer_instance

-- coverage: 5.3.35 | accusative_iff | For north and south, enap reaches dependent accusative only with a near reading and a nominative or locative source.
-- coverage: 2.3.31 | accusative_iff | In the shared directional inventory only enap governs accusative and it always permits genitive as well.
-- connects: Panini.Batch.B110 | Panini.Batch.B025 | accusative_iff | The generated directional piece, with suffix identity intact, conditions the reference noun's alternative cases.
theorem accusative_iff (a : B110.Axis) (c : B110.SourceCase) (d : B110.Distance)
    (p : B110.Piece) :
    (p, .acc) ∈ directional a c d ↔
      near a c d ∧ p = enap a ∧ (p, .gen) ∈ directional a c d := by
  have only : (directional a c d).filter (fun x => x.2 == .acc) =
      if near a c d then [(enap a, .acc)] else [] := by
    cases a <;> cases c <;> cases d <;> decide
  have also : (enap a, .gen) ∈ directional a c d ↔ near a c d := by
    cases a <;> cases c <;> cases d <;> decide
  have h := congrArg (fun xs => (p, Case.acc) ∈ xs) only
  by_cases ok : near a c d
  · simp [ok] at h
    rw [h]
    simp only [ok, true_and]
    exact ⟨fun e => ⟨e, e.symm ▸ also.mpr ok⟩, And.left⟩
  · simp [ok] at h
    simp [ok, h]

def directionalForms (a : B110.Axis) (c : B110.SourceCase) (d : B110.Distance)
    (b : String) (g : Gender) (n : Count) : List (String × String) :=
  (directional a c d).flatMap fun z =>
    (Paradigm.forms b g z.2 n).map (z.1.word, ·)

private theorem projected (a : B110.Axis) (c : B110.SourceCase) (d : B110.Distance)
    (r : Case) :
    (∃ p, (p, r) ∈ directional a c d ∧ p.word = (enap a).word) ↔
      near a c d ∧ (r = .acc ∨ r = .gen) := by
  have hh : ((directional a c d).filter (fun z => z.1.word == (enap a).word)).map Prod.snd =
      if near a c d then [.acc, .gen] else [] := by
    cases a <;> cases c <;> cases d <;> decide
  have h := congrArg (fun xs => r ∈ xs) hh
  by_cases ok : near a c d <;> simp [ok] at h ⊢ <;> exact h

-- connects: Panini.Batch.B110 | Panini.Grammar.Paradigm | enap_iff | At dakṣiṇena and uttareṇa only the accusative and genitive cells of the dependent are admitted, with the source restriction recovered from the governor spelling.
theorem enap_iff (a : B110.Axis) (c : B110.SourceCase) (d : B110.Distance)
    (b w : String) (g : Gender) (n : Count) :
    ((enap a).word, w) ∈ directionalForms a c d b g n ↔
      near a c d ∧ (w ∈ Paradigm.forms b g .acc n ∨ w ∈ Paradigm.forms b g .gen n) := by
  simp only [directionalForms, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨p, k⟩, hp, _, hw, he, rfl⟩
    obtain ⟨h, rfl | rfl⟩ := (projected a c d k).mp ⟨p, hp, he⟩
    · exact ⟨h, .inl hw⟩
    · exact ⟨h, .inr hw⟩
  · rintro ⟨h, hw | hw⟩
    · obtain ⟨p, hp, he⟩ := (projected a c d .acc).mpr ⟨h, .inl rfl⟩
      exact ⟨(p, .acc), hp, _, hw, he, rfl⟩
    · obtain ⟨p, hp, he⟩ := (projected a c d .gen).mpr ⟨h, .inr rfl⟩
      exact ⟨(p, .gen), hp, _, hw, he, rfl⟩

example :
    directionalForms .dakshina .loc .near "grām" .masc .sg =
      [("dakṣiṇataḥ", "grāmasya"), ("dakṣiṇena", "grāmam"), ("dakṣiṇena", "grāmasya"),
       ("dakṣiṇā", "grāmāt"), ("dakṣiṇā", "grāmād")] ∧
    directionalForms .uttara .nom .near "grām" .masc .sg =
      [("uttarataḥ", "grāmasya"), ("uttareṇa", "grāmam"), ("uttareṇa", "grāmasya")] ∧
    directionalForms .uttara .abl .near "grām" .masc .sg = [("uttarataḥ", "grāmasya")] := by
  decide

/-! ## Realizing and recovering a pair

The number argument belongs to the second term. The first term either
agrees in number or is the singular distance expression. We retain the
case pair even when several paths have identical word pairs. -/

abbrev Row := B025.Case × B025.Case
abbrev Words := String × String

structure Frame where
  left : String
  leftGender : Gender
  right : String
  rightGender : Gender
  agreeNumber : Bool
  choices : List Row
  deriving DecidableEq, Repr

def Frame.firstNumber (q : Frame) (n : Count) : Count :=
  if q.agreeNumber then n else .sg

def Frame.paths (q : Frame) (n : Count) : List (Row × Words) :=
  q.choices.flatMap fun r =>
    (Paradigm.forms q.left q.leftGender (middleRow r.1) (q.firstNumber n)).flatMap fun x =>
      (Paradigm.forms q.right q.rightGender (middleRow r.2) n).map fun y => (r, x, y)

def Frame.recover (q : Frame) (w : Words) : List (Row × Count) :=
  let xs := Paradigm.search q.left q.leftGender w.1
  let ys := Paradigm.search q.right q.rightGender w.2
  q.choices.flatMap fun r =>
    ([Count.sg, .du, .pl].filter fun n =>
      (xs.contains (middleRow r.1, q.firstNumber n)) &&
        (ys.contains (middleRow r.2, n))).map (r, ·)

theorem paths_iff (q : Frame) (r : Row) (n : Count) (w : Words) :
    (r, w) ∈ q.paths n ↔ r ∈ q.choices ∧
      w.1 ∈ Paradigm.forms q.left q.leftGender (middleRow r.1) (q.firstNumber n) ∧
      w.2 ∈ Paradigm.forms q.right q.rightGender (middleRow r.2) n := by
  rcases w with ⟨x, y⟩
  simp only [Frame.paths, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hr, _, hx, _, hy, rfl, rfl, rfl⟩
    exact ⟨hr, hx, hy⟩
  · exact fun ⟨hr, hx, hy⟩ => ⟨r, hr, x, hx, y, hy, rfl, rfl, rfl⟩

theorem recover_iff (q : Frame) (r : Row) (n : Count) (w : Words) :
    (r, n) ∈ q.recover w ↔ (r, w) ∈ q.paths n := by
  have hn : n ∈ [Count.sg, .du, .pl] := by cases n <;> decide
  simp only [Frame.recover, List.mem_flatMap, List.mem_map, Prod.mk.injEq, List.mem_filter,
    Bool.and_eq_true, List.contains_iff_mem, Paradigm.mem_search_iff, paths_iff]
  constructor
  · rintro ⟨_, hr, _, ⟨_, hx, hy⟩, rfl, rfl⟩
    exact ⟨hr, hx, hy⟩
  · exact fun ⟨hr, hx, hy⟩ => ⟨r, hr, n, ⟨hn, hx, hy⟩, rfl, rfl⟩

/-- A test independent of the stem strings and spelling alternatives. -/
def matchCell (g : Gender) (x y : B025.Case) (n m : Count) : Prop :=
  (middleRow y, m) ∈ Paradigm.readings g (middleRow x) n

instance (g : Gender) (x y : B025.Case) (n m : Count) : Decidable (matchCell g x y n m) := by
  unfold matchCell
  infer_instance

theorem read_generated {q : Frame} {r : Row} {n : Count} {w : Words}
    (h : (r, w) ∈ q.paths n) (s : Row) (m : Count) :
    (s, m) ∈ q.recover w ↔ s ∈ q.choices ∧
      matchCell q.leftGender r.1 s.1 (q.firstNumber n) (q.firstNumber m) ∧
      matchCell q.rightGender r.2 s.2 n m := by
  obtain ⟨_, hx, hy⟩ := (paths_iff _ _ _ _).mp h
  rw [recover_iff, paths_iff, ← Paradigm.mem_search_iff, ← Paradigm.mem_search_iff,
    Paradigm.search_exact hx, Paradigm.search_exact hy]
  rfl

/-! ## Distance

The first slot is the non-substantival expression itself. The reference
noun may have any of the three numbers. Supply the uninflected body of
the latter as for Paradigm.forms. -/

inductive Span where
  | dura | viprakrsta | antika | abhyasa
  deriving DecidableEq, Repr

def Span.key : Span → String
  | .dura => "दूर"
  | .viprakrsta => "विप्रकृष्ट"
  | .antika => "अन्तिक"
  | .abhyasa => "अभ्याश"

def Span.body : Span → String
  | .dura => "dūr"
  | .viprakrsta => "viprakṛṣṭ"
  | .antika => "antik"
  | .abhyasa => "abhyāś"

def distance (d : Span) (substantive : Bool) (b : String) (g : Gender) : Frame :=
  ⟨d.body, .neuter, b, g, false, B025.distancePhrase d.key substantive⟩

def eight : List Row :=
  [(.acc, .abl), (.acc, .gen), (.ins, .abl), (.ins, .gen),
   (.abl, .abl), (.abl, .gen), (.loc, .abl), (.loc, .gen)]

theorem distance_choices (d : Span) (substantive : Bool) (b : String) (g : Gender) :
    (distance d substantive b g).choices = if substantive then [] else eight := by
  change B025.distancePhrase d.key substantive = _
  cases d <;> cases substantive <;> decide

-- coverage: 2.3.34 | distance_iff | For four distance expressions the reference admits ablative and genitive independently of the case of the distance word.
-- coverage: 2.3.35 | distance_iff | Non-substantival distance expressions admit accusative, instrumental and ablative in the first slot.
-- coverage: 2.3.36 | distance_iff | The locative is a fourth first-slot alternative. It does not transfer to the reference noun.
-- connects: Panini.Batch.B025 | Panini.Grammar.Paradigm | distance_iff | The independent semantic slots are inflected together, with the singular of the distance word fixed and the reference number supplied separately.
theorem distance_iff (d : Span) (substantive : Bool) (b : String) (g : Gender)
    (n : Count) (r : Row) (w : Words) :
    (r, w) ∈ (distance d substantive b g).paths n ↔
      substantive = false ∧ (r.1 = .acc ∨ r.1 = .ins ∨ r.1 = .abl ∨ r.1 = .loc) ∧
      (r.2 = .abl ∨ r.2 = .gen) ∧
      w.1 ∈ Paradigm.forms d.body .neuter (middleRow r.1) .sg ∧
      w.2 ∈ Paradigm.forms b g (middleRow r.2) n := by
  rw [paths_iff]
  have hd : d.key ∈ B025.distances := by cases d <;> decide
  cases substantive with
  | false =>
    simp only [distance, Frame.firstNumber, B025.distance_with_locative _ hd, and_assoc,
      true_and, Bool.false_eq_true, if_false]
  | true => simp [distance, B025.substantive_excluded]

private theorem cross_length {α β γ : Type} (xs : List α) (ys : List β)
    (f : α → β → γ) :
    (xs.flatMap (fun x => ys.map (f x))).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]

/-- Eight grammatical pairs produce different path counts depending on
whether the reference has the additional singular pause option. -/
theorem distance_length (d : Span) (s : Bool) (b : String) (g : Gender) (n : Count) :
    ((distance d s b g).paths n).length =
      if s then 0 else if n = .sg then 15 else 10 := by
  rw [Frame.paths, distance_choices, List.length_flatMap]
  simp only [cross_length, Paradigm.alternatives]
  cases s <;> cases n <;> rfl

private theorem distance_test (g : Gender) (n m : Count) :
    ∀ r ∈ eight, ∀ s ∈ eight,
      matchCell .neuter r.1 s.1 .sg .sg →
      matchCell g r.2 s.2 n m → s = r ∧ m = n := by
  cases g <;> cases n <;> cases m <;> decide +kernel

/-- Number is unknown at recovery. Even the shared neuter ending -e
locates the first slot uniquely because a dual head is unavailable. -/
theorem distance_unique {d : Span} {b : String} {g : Gender} {r : Row}
    {w : Words} {n : Count} (h : (r, w) ∈ (distance d false b g).paths n)
    (s : Row) (m : Count) :
    (s, m) ∈ (distance d false b g).recover w ↔ s = r ∧ m = n := by
  constructor
  · intro hs
    have hr := ((paths_iff _ _ _ _).mp h).1
    obtain ⟨hs, hx, hy⟩ := (read_generated h s m).mp hs
    rw [distance_choices] at hr hs
    exact distance_test g n m r hr s hs hx hy
  · rintro ⟨rfl, rfl⟩
    exact (recover_iff _ _ _ _).mpr h

example :
    let q := distance .dura false "grām" .masc
    q.recover ("dūre", "grāmasya") = [((.loc, .gen), .sg)] ∧
    q.recover ("dūreṇa", "grāmāt") = [((.ins, .abl), .sg)] ∧
    q.recover ("dūrād", "grāmād") = [((.abl, .abl), .sg)] ∧
    q.recover ("dūram", "grāmayoḥ") = [((.acc, .gen), .du)] ∧
    q.recover ("dūre", "grāme") = [] ∧
    (distance .dura true "grām" .masc).paths .sg = [] := by decide

/-! ## Agreement in the absolute

Here both terms have the same gender and number. The participant comes
first and its short-a participle second. The two identifiers concern
the actions themselves. The constructions and examples concern only
the indicating part of the sentence. -/

open B025 (Referent)

def distinctActions (x y : Referent) : Prop :=
  ∃ a b, x = .action a ∧ y = .action b ∧ a ≠ b

def locPair : Row := (.loc, .loc)
def genPair : Row := (.gen, .gen)

def absolute (x y : Referent) (disregard : Bool) (l r : String) (g : Gender) : Frame :=
  ⟨l, g, r, g, true, B025.absoluteCases x y disregard⟩

theorem agreement (x y : Referent) (t : Bool) (s : Row) :
    s ∈ B025.absoluteCases x y t ↔
      distinctActions x y ∧ (s = locPair ∨ s = genPair ∧ t = true) := by
  cases x <;> cases y <;> cases t <;>
    simp [B025.absoluteCases, B025.agree, locPair, genPair, distinctActions]
  all_goals split <;> simp_all [B025.agree]

-- coverage: 2.3.37 | absolute_iff | In a supplied indication relation the participant and participle take the agreeing locative only for distinct actions, with both forms sharing number.
-- coverage: 2.3.38 | absolute_iff | Disregard adds the agreeing genitive without losing the locative. No mixed-case analysis is licensed.
-- connects: Panini.Batch.B025 | Panini.Grammar.Paradigm | absolute_iff | The directed action test and matching case choice determine the two inflected words at each shared number.
theorem absolute_iff (x y : Referent) (t : Bool) (l r : String) (g : Gender)
    (s : Row) (n : Count) (w : Words) :
    (s, w) ∈ (absolute x y t l r g).paths n ↔
      distinctActions x y ∧ (s = locPair ∨ s = genPair ∧ t = true) ∧
      w.1 ∈ Paradigm.forms l g (middleRow s.1) n ∧
      w.2 ∈ Paradigm.forms r g (middleRow s.2) n := by
  rw [paths_iff]
  simp only [absolute, Frame.firstNumber, agreement, if_true, and_assoc]

private theorem diagonal_match {t : Bool} {u v : Row}
    (hu : u = locPair ∨ u = genPair ∧ t = true)
    (hv : v = locPair ∨ v = genPair ∧ t = true)
    (g : Gender) (n m : Count) :
    matchCell g u.1 v.1 n m ∧ matchCell g u.2 v.2 n m ↔
      m = n ∧ (v = u ∨ n = .du) := by
  rcases hu with rfl | ⟨rfl, _⟩ <;> rcases hv with rfl | ⟨rfl, _⟩ <;>
    cases g <;> cases n <;> cases m <;> decide

/-- With the event analysis given, recover the number from both words.
Either case pair fits a dual only when the semantic test licenses it. -/
theorem absolute_inverse {x y : Referent} {t : Bool} {l r : String} {g : Gender}
    {u : Row} {w : Words} {n : Count}
    (h : (u, w) ∈ (absolute x y t l r g).paths n) (v : Row) (m : Count) :
    (v, m) ∈ (absolute x y t l r g).recover w ↔
      (v = locPair ∨ v = genPair ∧ t = true) ∧ m = n ∧ (v = u ∨ n = .du) := by
  obtain ⟨ha, hu, _⟩ := (absolute_iff _ _ _ _ _ _ _ _ _).mp h
  rw [read_generated h]
  simp only [absolute, Frame.firstNumber, agreement, ha, true_and, if_true]
  exact and_congr_right (fun hv => diagonal_match hu hv g n m)

/-- When does the genitive added by disregard give a form also
available in the ordinary locative absolute? -/
theorem disregard_hidden (x y : Referent) (t : Bool) (l r : String) (g : Gender) (n : Count) :
    (∃ w, (genPair, w) ∈ (absolute x y t l r g).paths n ∧
          (locPair, w) ∈ (absolute x y false l r g).paths n) ↔
      distinctActions x y ∧ t = true ∧ n = .du := by
  constructor
  · rintro ⟨w, hg, hl⟩
    obtain ⟨ha, hk, _⟩ := (absolute_iff _ _ _ _ _ _ _ _ _).mp hg
    have he : (locPair, w) ∈ (absolute x y t l r g).paths n := by
      rw [absolute_iff] at hl ⊢
      exact ⟨ha, .inl rfl, hl.2.2⟩
    have hh := (absolute_inverse hg locPair n).mp ((recover_iff _ _ _ _).mpr he)
    exact ⟨ha, (hk.resolve_left (by decide)).2, hh.2.2.resolve_left (by decide)⟩
  · rintro ⟨ha, rfl, rfl⟩
    let w := (Paradigm.form l g .loc .du, Paradigm.form r g .loc .du)
    have hl (b : Bool) : (locPair, w) ∈ (absolute x y b l r g).paths .du :=
      (absolute_iff _ _ _ _ _ _ _ _ _).mpr ⟨ha, .inl rfl,
        Paradigm.form_mem _ _ _ _, Paradigm.form_mem _ _ _ _⟩
    exact ⟨w, (recover_iff _ _ _ _).mp ((absolute_inverse (hl true) genPair .du).mpr
      ⟨.inr ⟨rfl, rfl⟩, rfl, .inr rfl⟩), hl false⟩

example :
    let q := absolute (.action 1) (.action 2) true "bāl" "yācamān" .masc
    q.recover ("bālayoḥ", "yācamānayoḥ") = [(locPair, .du), (genPair, .du)] ∧
    q.recover ("bālasya", "yācamānasya") = [(genPair, .sg)] ∧
    q.recover ("bāle", "yācamānasya") = [] ∧
    (absolute (.action 1) (.action 2) false "sūry" "udit" .masc).paths .sg =
      [(locPair, "sūrye", "udite")] ∧
    (absolute (.action 1) (.action 1) true "bāl" "yācamān" .masc).paths .sg = [] ∧
    (absolute (.entity 1) (.action 2) true "bāl" "yācamān" .masc).paths .sg = [] := by
  decide

/-! ## A dependent of āyukta or kuśala

Under the āsevā reading the dependent can have either of the same two
cases as with a relation word such as svāmin. By contrast, a simple
unexpressed locus (the cart in the yoking example) gets only the
ordinary locative. We take this role from an independent analysis.
Failure of the special rule alone never diagnoses a locus. -/

open CaseRealization (fixed generate generate_iff mem_analyze)

def special (a : B026.Adjective) (s : B026.Reading) (prati : Bool) : Roles.Choices :=
  fixed ((B026.adjectiveCases a s prati).map Roles.nominalRow)

def locus : Roles.Choices := fixed [Roles.nominalRow (B026.ordinary .locus)]

def engaged (a : B026.Adjective) (s : B026.Reading) (prati : Bool) : Prop :=
  (a = .ayukta ∨ a = .kushala) ∧ s = .engagement ∧ prati = false

private theorem has_gen (a : B026.Adjective) (s : B026.Reading) (p : Bool) (n : Count) :
    Case.gen ∈ special a s p (Roles.nominalCount n) ↔ engaged a s p := by
  change Case.gen ∈ (B026.adjectiveCases a s p).map Roles.nominalRow ↔ _
  unfold engaged
  cases a <;> cases s <;> cases p <;> decide

-- connects: Panini.Batch.B026 | Panini.Derivation.CaseRealization | shared_rows | The two engagement adjectives give exactly the same dependent cases as every one of the seven relation words.
theorem shared_rows (a : B026.Adjective) (s : B026.Reading) (p : Bool)
    (w : String) (hw : w ∈ B025.relations) :
    special a s p = CaseRealization.dependent w ↔ engaged a s p := by
  rw [CaseRealization.dependent, (B025.relational_choice w).mpr hw]
  constructor
  · intro h
    exact (has_gen a s p .sg).mp (by rw [h]; decide)
  · rintro ⟨ha, hs, rfl⟩
    rw [special, (B026.engagedCases a s).mpr ⟨ha, hs⟩]
    rfl

-- coverage: 2.3.40 | engagement_forms | The additional genitive of the two engagement adjectives is exact within B026's particle sample. Every such input also licenses the corresponding locative.
-- connects: Panini.Batch.B026 | Panini.Derivation.CaseRealization | engagement_forms | Lift the engagement and particle restrictions to all spellings of any supported dependent at the chosen count.
theorem engagement_forms (a : B026.Adjective) (s : B026.Reading) (p : Bool)
    {stem b : String} (hb : Retroflex.base? stem = some b) (g : Gender)
    (k : Nat) (n : Count) (x : String) :
    (((Case.gen, n), x) ∈ generate (special a s p) stem g k ↔
      engaged a s p ∧ NumberCase.number? k = some n ∧ x ∈ Paradigm.forms b g .gen n) ∧
    (engaged a s p → (((Case.loc, n), x) ∈ generate (special a s p) stem g k ↔
      NumberCase.number? k = some n ∧ x ∈ Paradigm.forms b g .loc n)) := by
  have hg := has_gen a s p n
  have hl (h : engaged a s p) : Case.loc ∈ special a s p (Roles.nominalCount n) := by
    rw [(shared_rows _ _ _ "स्वामिन्" (by decide)).mpr h]
    change Case.loc ∈ (B025.dependentCases (.plain "स्वामिन्")).map middleRow
    decide
  simp only [generate_iff, mem_analyze, Paradigm.analyze, hb, Paradigm.mem_search_iff, hg]
  constructor
  · exact ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩
  · intro h
    simp [hl h]

/-- A licensed special genitive is also a possible ordinary locus form
of that same noun exactly at count two. This compares the observable
forms of two supplied interpretations. -/
theorem looks_locative {a : B026.Adjective} {s : B026.Reading} {p : Bool}
    {stem b x : String} (hb : Retroflex.base? stem = some b) {g : Gender} {k : Nat} {n : Count}
    (h : ((Case.gen, n), x) ∈ generate (special a s p) stem g k) :
    ((Case.loc, n), x) ∈ generate locus stem g k ↔ k = 2 := by
  obtain ⟨_, hn, hw⟩ := (engagement_forms _ _ _ hb _ _ _ _).1.mp h
  rw [generate_iff, mem_analyze, Paradigm.analyze_exact hb hw, ← (NumberCase.count_iff k).2.2.1,
    hn]
  simp only [locus, fixed, B026.ordinary, Roles.nominalRow]
  cases n <;> cases g <;> decide

example :
    (generate (special .ayukta .engagement false) "kaṭakaraṇa" .neuter 1).map Prod.snd =
      ["kaṭakaraṇasya", "kaṭakaraṇe"] ∧
    (generate (special .kushala .engagement false) "kaṭakaraṇa" .neuter 2).map Prod.snd =
      ["kaṭakaraṇayoḥ", "kaṭakaraṇayoḥ"] ∧
    generate (special .ayukta .factual false) "śakaṭa" .neuter 1 = [] ∧
    (generate locus "śakaṭa" .neuter 1).map Prod.snd = ["śakaṭe"] ∧
    generate (special .kushala .engagement true) "kaṭakaraṇa" .neuter 1 = [] := by decide

/-! ## The same reference noun under two governors

Compare dakṣiṇena grāmasya with dūram grāmasya. The overlap is exactly
genitive, even allowing the two analyses to propose different numbers.
Neither the raw dual ambiguity nor either ablative spelling enlarges it. -/

private theorem overlap_test (g : Gender) (n m : Count) :
    (matchCell g .abl .acc n m ∨ matchCell g .abl .gen n m ↔ False) ∧
    (matchCell g .gen .acc n m ∨ matchCell g .gen .gen n m ↔ m = n) := by
  cases g <;> cases n <;> cases m <;> decide

-- connects: Panini.Batch.B110 | Panini.Batch.B025 | common_reference | Of the two cases after a distance expression only genitive can also occur with the enap word at the same spelling and number.
theorem common_reference {d : Span} {b : String} {g : Gender} {r : Row}
    {w : Words} {n : Count} (h : (r, w) ∈ (distance d false b g).paths n)
    (a : B110.Axis) (c : B110.SourceCase) (dist : B110.Distance) (m : Count) :
    ((enap a).word, w.2) ∈ directionalForms a c dist b g m ↔
      near a c dist ∧ r.2 = .gen ∧ m = n := by
  obtain ⟨_, _, hr, _, hw⟩ := (distance_iff _ _ _ _ _ _ _).mp h
  rw [enap_iff, ← Paradigm.mem_search_iff, ← Paradigm.mem_search_iff, Paradigm.search_exact hw]
  apply and_congr_right
  intro _
  change (matchCell g r.2 .acc n m ∨ matchCell g r.2 .gen n m) ↔ _
  rcases hr with hr | hr
  · simp [hr, (overlap_test g n m).1]
  · rw [hr, (overlap_test g n m).2]
    simp

end Panini.Derivation.AblativeChoices
