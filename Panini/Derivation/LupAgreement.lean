import Panini.Derivation.PlaceName

/-!
# What agreement reveals about a silent suffix

Compare two accounts of the same five masculine short-a district names.
One starts with the actual residence analysis in PlaceName, including
the genitive supporting case, evidence, aṇ and lup. The other stores
the conventional masculine nominative and reads its number. The seven
cases **of the resulting name** are independent of the supporting case.
Only the first account requires evidence of residence.

The qualifier list is an analyzed dependency path. A direct quality
shares the controller. A class noun janapada starts its own singular
agreement, including for adjectives attached through it. We realize
each word separately, at pause, in the same case. Daughter words are
licensed ordinary masculine short-a stems, supplied without the final a.
Do not infer attachment from linear order. Exclude human lup, vocatives,
special pronominal endings, external sandhi and accent. Oblique phrases
are predictions of this restricted model. Comparisons of accounts are
observational tests, not assertions that the arguments of 1.2.53–55
constitute additional suffix prescriptions.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.51.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.52.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.53.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.54.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.55.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.69.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.81.htm
-/

namespace Panini.Derivation.LupAgreement

open Batch Grammar
open B063 (Case)
open B007 (Features Account men district)

inductive District where
  | pancala | matsya | anga | vanga | magadha
  deriving Repr, DecidableEq

def District.reading : District → PlaceName.Reading
  | .pancala => .pancala | .matsya => .matsya | .anga => .anga
  | .vanga => .vanga | .magadha => .magadha

def District.body (n : District) := B076.strip n.reading.stem

/-- The nominatives under 1.2.51. These are the independent input to
the conventional account, not computed by the residence hypothesis. -/
def District.recorded : District → String
  | .pancala => "pañcālāḥ"
  | .matsya => "matsyāḥ"
  | .anga => "aṅgāḥ"
  | .vanga => "vaṅgāḥ"
  | .magadha => "magadhāḥ"

structure Head where
  body : String
  agreement : Features
  history : Option B076.Plan
  deriving DecidableEq

def heads (q : PlaceName.Context) (n : District) : Account → List Head
  | .byResidence => (PlaceName.derive q n.reading).map fun b =>
      ⟨B076.strip b.stem, b.agreement, some b.plan⟩
  | .conventional => (B007.readMasculineNom n.body n.recorded).toList.map fun k =>
      ⟨n.body, ⟨.masculine, k⟩, none⟩

-- coverage: 1.2.51 | residence | The five district branches inherit masculine plural from residents even though the referent is one district.
-- coverage: 4.2.81 | residence | Each supported genitive residence derivation yields a single aṇ subject to lup, preserving the base.
-- connects: Panini.Derivation.PlaceName | Panini.Batch.B007 | residence | Use the actual licensed branch to provide features and retain the suffix history.
theorem residence (q : PlaceName.Context) (n : District) :
    heads q n .byResidence = if PlaceName.Licensed q n.reading then
      [⟨n.body, men, some (.lup .aN)⟩] else [] := by
  rw [heads, PlaceName.derive_eq]
  split
  · cases n <;> rfl
  · rfl

-- coverage: 1.2.54 | conventional | The recorded masculine nominative yields plural agreement without postulating a suffix or requiring a residence fact.
-- connects: Panini.Batch.B007 | Panini.Batch.B076 | conventional | Read the number in the conventional citation using the unextended short-a body.
theorem conventional (q : PlaceName.Context) (n : District) :
    heads q n .conventional = [⟨n.body, men, none⟩] := by
  cases n <;> rfl

inductive Attribute where
  | quality (body : String)
  | janapada
  deriving DecidableEq, Repr

def Attribute.body : Attribute → String
  | .quality s => s
  | .janapada => "janapad"

def Attribute.modifier : Attribute → B007.Modifier
  | .quality _ => .quality
  | .janapada => .classNoun district

def next (f : Features) (a : Attribute) := B007.follow f [a.modifier]

theorem path (f : Features) (as : List Attribute) :
    as.foldl next f = B007.follow f (as.map Attribute.modifier) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => rw [List.foldl_cons, ih]; cases a <;> rfl

/-- Choose the case once. Inflect each dependent under the agreement
controller at its own attachment point. Keep both ablative pause forms. -/
def inflect (c : Case) (f : Features) (body : String) : List String :=
  if f.gender = .masculine then Paradigm.forms body .masc c (PlaceName.count f.number)
  else []

def phrases (c : Case) (f : Features) : List Attribute → List (List String)
  | [] => [[]]
  | a :: rest =>
    let own := next f a
    (inflect c own a.body).flatMap fun w => (phrases c own rest).map (w :: ·)

theorem phrase_cons (c : Case) (f : Features) (a : Attribute) (as : List Attribute)
    (w : String) (ws : List String) :
    w :: ws ∈ phrases c f (a :: as) ↔
      w ∈ inflect c (next f a) a.body ∧ ws ∈ phrases c (next f a) as := by
  simp [phrases]

theorem phrase_nonempty (c : Case) {f : Features} (hf : f.gender = .masculine)
    (as : List Attribute) : ∃ ws, ws ∈ phrases c f as := by
  induction as generalizing f with
  | nil => exact ⟨[], by simp [phrases]⟩
  | cons a as ih =>
    have hm : (next f a).gender = .masculine := by cases a <;> first | exact hf | rfl
    obtain ⟨ws, h⟩ := ih hm
    refine ⟨Paradigm.form a.body .masc c (PlaceName.count (next f a).number) :: ws, (phrase_cons ..).mpr ⟨?_, h⟩⟩
    rw [inflect, if_pos hm]
    exact Paradigm.form_mem _ _ _ _

def obliquePair (c d : Case) : Prop :=
  c ∈ [Case.dat, .abl] ∧ d ∈ [Case.dat, .abl]

/-- For a fixed lexical body, both pause variants of the ablative
singular are unambiguous. Only the plural has a dative/ablative tie. -/
theorem shared_word {w s : String} {c : Case} {f : Features}
    (hf : f = men ∨ f = district) (hw : w ∈ inflect c f s) (d : Case) :
    w ∈ inflect d f s ↔ c = d ∨ (f = men ∧ obliquePair c d) := by
  rcases hf with rfl | rfl
  · change w ∈ Paradigm.forms s .masc c .pl at hw
    change w ∈ Paradigm.forms s .masc d .pl ↔ _
    rw [← Paradigm.mem_search_iff, Paradigm.search_exact hw]
    cases c <;> cases d <;> unfold obliquePair <;> decide
  · change w ∈ Paradigm.forms s .masc c .sg at hw
    change w ∈ Paradigm.forms s .masc d .sg ↔ _
    rw [← Paradigm.mem_search_iff, Paradigm.search_exact hw]
    cases c <;> cases d <;> unfold obliquePair <;> decide

private theorem follow_masc {f : Features} (hf : f = men ∨ f = district) (a : Attribute) :
    next f a = men ∨ next f a = district := by
  cases a
  · exact hf
  · exact Or.inr rfl

private theorem next_plural (f : Features) (a : Attribute) :
    next f a = men ↔ f = men ∧ a ≠ .janapada := by
  cases a <;> simp [next, Attribute.modifier, B007.follow, district, men]

-- coverage: 1.2.52 | shared_phrase | Every direct quality preserves resident number. The first class noun switches to its own singular and breaks the dative/ablative plural ambiguity for the entire phrase.
-- connects: Panini.Batch.B007 | Panini.Grammar.Paradigm | shared_phrase | Propagate the agreement controller and characterize all possible common cases on arbitrary paths, including both ablative spellings.
theorem shared_phrase {c : Case} {f : Features} {as : List Attribute} {ws : List String}
    (hf : f = men ∨ f = district) (hw : ws ∈ phrases c f as) (d : Case) :
    ws ∈ phrases d f as ↔ c = d ∨ as = [] ∨
      (f = men ∧ .janapada ∉ as ∧ obliquePair c d) := by
  induction as generalizing f ws with
  | nil => simpa [phrases] using hw
  | cons a as ih =>
    by_cases he : c = d
    · subst d; simp [hw]
    cases ws with
    | nil => simp [phrases] at hw
    | cons w ws =>
      rw [phrase_cons] at hw ⊢
      have ha := follow_masc hf a
      rw [shared_word ha hw.1 d, ih ha hw.2, next_plural]
      simp only [he, false_or, List.cons_ne_nil, List.mem_cons, not_or]
      constructor
      · rintro ⟨⟨⟨hm, hn⟩, hc⟩, rfl | ⟨_, ht, _⟩⟩
        · exact ⟨hm, ⟨Ne.symm hn, by simp⟩, hc⟩
        · exact ⟨hm, ⟨Ne.symm hn, ht⟩, hc⟩
      · rintro ⟨hm, ⟨hn, ht⟩, hc⟩
        exact ⟨⟨⟨hm, Ne.symm hn⟩, hc⟩, Or.inr ⟨⟨hm, Ne.symm hn⟩, ht, hc⟩⟩

/-- For the initial word use the identity transition, the same operation
as a directly attached quality, to emit the head under its own features. -/
def phrase (c : Case) (f : Features) (body : String) (as : List Attribute) :=
  phrases c f (.quality body :: as)

def generate (q : PlaceName.Context) (n : District) (account : Account) (c : Case)
    (as : List Attribute) : List (List String) :=
  (heads q n account).flatMap fun h => phrase c h.agreement h.body as

abbrev Available (q : PlaceName.Context) (n : District) (account : Account) : Prop :=
  account = .conventional ∨ PlaceName.Licensed q n.reading

theorem generate_eq (q : PlaceName.Context) (n : District) (a : Account) (c : Case)
    (as : List Attribute) :
    generate q n a c as = if Available q n a then phrase c men n.body as else [] := by
  cases a
  · simp [generate, conventional, Available]
  · simp [generate, residence, Available]
    split <;> simp

theorem generate_iff (q : PlaceName.Context) (n : District) (a : Account)
    (c : Case) (as : List Attribute) (ws : List String) :
    ws ∈ generate q n a c as ↔ Available q n a ∧ ws ∈ phrase c men n.body as := by
  rw [generate_eq]
  split
  · rename_i h; exact ⟨fun hw => ⟨h, hw⟩, And.right⟩
  · rename_i h; exact ⟨fun hf => False.elim (by contradiction), fun hm => False.elim (h hm.1)⟩

-- coverage: 1.2.53 | observational_equivalence | With residence evidence, every case and every qualifier path is identical under the conventional and lup accounts.
-- coverage: 1.2.55 | observational_equivalence | Without evidence of the required relation, the conventional name still inflects while the strict relational account cannot produce the phrase.
-- connects: Panini.Derivation.PlaceName | Panini.Grammar.Paradigm | observational_equivalence | Precisely characterize when the two accounts predict equal full word lists.
theorem observational_equivalence (q : PlaceName.Context) (n : District)
    (c : Case) (as : List Attribute) :
    generate q n .conventional c as = generate q n .byResidence c as ↔
      PlaceName.Licensed q n.reading := by
  have hn : phrase c men n.body as ≠ [] := by
    obtain ⟨_, hw⟩ := phrase_nonempty c (f := men) rfl (.quality n.body :: as)
    exact List.ne_nil_of_mem hw
  simp [generate_eq, Available]
  split
  · rename_i h; exact iff_of_true rfl h
  · rename_i h; exact iff_of_false hn h

/-! ## Recovering the name, account and case -/

structure Reading where
  name : District
  account : Account
  grammaticalCase : Case
  deriving DecidableEq, Repr

def readings : List Reading :=
  [District.pancala, .matsya, .anga, .vanga, .magadha].flatMap fun n =>
    [Account.conventional, .byResidence].flatMap fun a =>
      [Case.nom, .acc, .instr, .dat, .abl, .gen, .loc].map fun c => ⟨n, a, c⟩

def analyze (q : PlaceName.Context) (as : List Attribute) (ws : List String) : List Reading :=
  readings.filter fun r => decide (ws ∈ generate q r.name r.account r.grammaticalCase as)

theorem analyze_iff (q : PlaceName.Context) (as : List Attribute) (ws : List String)
    (r : Reading) :
    r ∈ analyze q as ws ↔ ws ∈ generate q r.name r.account r.grammaticalCase as := by
  have hr : r ∈ readings := by
    obtain ⟨n, a, c⟩ := r
    refine List.mem_flatMap.mpr ⟨n, by cases n <;> decide, ?_⟩
    refine List.mem_flatMap.mpr ⟨a, by cases a <;> decide, ?_⟩
    exact List.mem_map.mpr ⟨c, by cases c <;> decide, rfl⟩
  simp [analyze, hr]

private theorem retained_prefix {n : District} {c : Case} {as : List Attribute}
    {ws : List String} (hw : ws ∈ phrase c men n.body as) :
    (ws.headD "").toList.take 3 = n.body.toList.take 3 := by
  cases ws with
  | nil => simp [phrase, phrases] at hw
  | cons w ws =>
    have h : w ∈ Paradigm.forms n.body .masc c .pl := ((phrase_cons ..).mp hw).1
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
    change (n.body ++ t).data.take 3 = _
    rw [String.data_append]
    cases n <;> rfl

private theorem distinct_prefix (n m : District) :
    n.body.toList.take 3 = m.body.toList.take 3 → n = m := by
  cases n <;> cases m <;> decide

/-- The entire inverse on generated inputs. Identity is recoverable in
the five-name lexicon. Adjectives alone cannot separate the two histories.
Only a class-free dative or ablative leaves case ambiguous. -/
theorem read_generated {q : PlaceName.Context} {n : District} {a : Account}
    {c : Case} {as : List Attribute} {ws : List String}
    (h : ws ∈ generate q n a c as) (r : Reading) :
    r ∈ analyze q as ws ↔ r.name = n ∧ Available q n r.account ∧
      (c = r.grammaticalCase ∨ (.janapada ∉ as ∧ obliquePair c r.grammaticalCase)) := by
  have first := ((generate_iff ..).mp h).2
  have same (d : Case) : ws ∈ phrase d men n.body as ↔
      c = d ∨ (.janapada ∉ as ∧ obliquePair c d) := by
    simpa [phrase] using shared_phrase (Or.inl rfl) first d
  obtain ⟨m, account, d⟩ := r
  rw [analyze_iff, generate_iff]
  dsimp only
  constructor
  · rintro ⟨ok, other⟩
    have hm := distinct_prefix m n ((retained_prefix other).symm.trans (retained_prefix first))
    subst m
    exact ⟨rfl, ok, (same d).mp other⟩
  · rintro ⟨rfl, ok, hs⟩
    exact ⟨ok, (same d).mpr hs⟩

def evidence (n : District) (related : Bool) : PlaceName.Context :=
  ⟨true, true, .genitive, if related then [n.reading.fact] else []⟩

def Head.reading (h : Head) : B007.PlaceReading :=
  ⟨h.history.map PlaceName.loss, h.agreement⟩

-- connects: Panini.Batch.B007 | Panini.Derivation.PlaceName | pancala_replay | Both original Pañcāla accounts are recovered with their respective suffix histories when the relation alone is varied.
theorem pancala_replay (related : Bool) (a : Account) :
    (heads (evidence .pancala related) .pancala a).map Head.reading =
      (B007.readPancala a related).toList := by
  cases related <;> cases a <;> rfl

/-- Holding the naming, place and supporting case conditions fixed,
remove just the relevant residence fact. This also separates failure
of the relation from an accidental failure to inflect. -/
theorem residence_probe (n : District) (related : Bool) (a : Account) (c : Case)
    (as : List Attribute) :
    (∃ ws, ws ∈ generate (evidence n related) n a c as) ↔
      a = .conventional ∨ related = true := by
  have hl : PlaceName.Licensed (evidence n related) n.reading ↔ related = true := by
    cases n <;> cases related <;> decide
  obtain ⟨ws, hw⟩ := phrase_nonempty c (f := men) rfl (.quality n.body :: as)
  constructor
  · rintro ⟨xs, h⟩
    exact ((generate_iff ..).mp h).1.imp_right hl.mp
  · intro h
    exact ⟨ws, (generate_iff ..).mpr ⟨h.imp_right hl.mpr, hw⟩⟩

/-- Even an arbitrarily long phrase cannot be used to reconstruct an
underlying suffix history in the presence of the residence evidence. -/
theorem no_history_decoder (q : PlaceName.Context) (n : District)
    (hq : PlaceName.Licensed q n.reading) (c : Case) (as : List Attribute) :
    ¬ ∃ decode : List String → Option B076.Plan,
      ∀ a, ∀ h ∈ heads q n a, ∀ ws ∈ phrase c h.agreement h.body as, decode ws = h.history := by
  rintro ⟨decode, correct⟩
  obtain ⟨ws, hw⟩ := phrase_nonempty c (f := men) rfl (.quality n.body :: as)
  have h₁ : decode ws = none :=
    correct .conventional ⟨n.body, men, none⟩ (by rw [conventional]; simp) ws hw
  have h₂ : decode ws = some (.lup .aN) :=
    correct .byResidence ⟨n.body, men, some (.lup .aN)⟩
      (by rw [residence, if_pos hq]; simp) ws hw
  exact Option.noConfusion (h₁.symm.trans h₂)

/-! ## A single kind, exemplified by barley

Yava as a single kind is a different use of jāti from a class noun
describing an individual district. Here the quantity choice belongs to
the whole phrase and is made once. An explicit numeral is supplied as
context and is not itself one of the short-a adjectives. As in the
Kāśikā ad 1.2.58, the singular is mandatory in that counted reading.
The example uses the separately inflected forms before external sandhi.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.58.htm
-/

/-- Independent word-by-word analysis, including rejection of an
unmatched tail on either side. -/
def concord (c : Case) (n : B063.Count) : List String → List String → Prop
  | [], [] => True
  | body :: bs, w :: ws =>
    (c, n) ∈ Paradigm.search body .masc w ∧ concord c n bs ws
  | _, _ => False

theorem direct_concord (c : Case) (n : B007.Number) (bs ws : List String) :
    ws ∈ phrases c ⟨.masculine, n⟩ (bs.map Attribute.quality) ↔
      concord c (PlaceName.count n) bs ws := by
  induction bs generalizing ws with
  | nil => cases ws <;> simp [phrases, concord]
  | cons b bs ih =>
    cases ws with
    | nil => simp [phrases, concord]
    | cons w ws =>
      rw [List.map_cons, phrase_cons, concord, Paradigm.mem_search_iff]
      exact and_congr Iff.rfl (ih ws)

theorem unique_number {c d : Case} {i j : B063.Count} {body : String} {bs ws : List String}
    (h : concord c i (body :: bs) ws) (k : concord d j (body :: bs) ws) : i = j := by
  cases ws with
  | nil => contradiction
  | cons w ws =>
    rw [concord, Paradigm.mem_search_iff] at h k
    exact Paradigm.masculine_number h.1 k.1

def barley (counted : Bool) (c : Case) (adjectives : List String) : List (List String) :=
  (B007.numbers false (.kind counted) .singular).flatMap fun n =>
    phrase c ⟨.masculine, n⟩ "yav" (adjectives.map Attribute.quality)

-- coverage: 1.2.58 | barley_iff | For yava as one kind, precisely the fully singular or fully plural analyses work. An explicit numeral excludes plural.
-- connects: Panini.Batch.B007 | Panini.Grammar.Paradigm | barley_iff | Read every word against a common case and number and prove this exactly inverts whole-phrase generation.
theorem barley_iff (counted : Bool) (c : Case) (adjectives ws : List String) :
    ws ∈ barley counted c adjectives ↔
      concord c .sg ("yav" :: adjectives) ws ∨
      (counted = false ∧ concord c .pl ("yav" :: adjectives) ws) := by
  have one := direct_concord c .singular ("yav" :: adjectives) ws
  have many := direct_concord c .plural ("yav" :: adjectives) ws
  rw [List.map_cons] at one many
  cases counted <;> simp [barley, B007.numbers, phrase, one, many, PlaceName.count] <;>
    first | exact one | exact or_congr one many

/-- Direct qualifiers and the class noun with a dependent quality. -/
example :
    generate (evidence .pancala true) .pancala .byResidence .nom
      [.quality "ramaṇīy", .quality "bahvann"] = [["pañcālāḥ", "ramaṇīyāḥ", "bahvannāḥ"]] ∧
    generate (evidence .pancala false) .pancala .conventional .nom
      [.janapada, .quality "ramaṇīy"] = [["pañcālāḥ", "janapadaḥ", "ramaṇīyaḥ"]] := by
  decide +kernel

example :
    analyze (evidence .pancala true) [.quality "ramaṇīy"] ["pañcālebhyaḥ", "ramaṇīyebhyaḥ"] =
      [⟨.pancala, .conventional, .dat⟩, ⟨.pancala, .conventional, .abl⟩,
       ⟨.pancala, .byResidence, .dat⟩, ⟨.pancala, .byResidence, .abl⟩] ∧
    analyze (evidence .pancala false) [.janapada, .quality "ramaṇīy"]
      ["pañcālebhyaḥ", "janapadāya", "ramaṇīyāya"] = [⟨.pancala, .conventional, .dat⟩] ∧
    analyze (evidence .pancala true) [.quality "ramaṇīy"] ["pañcālāḥ", "ramaṇīyaḥ"] = [] := by
  decide +kernel

example : barley false .nom ["sampann"] =
    [["yavaḥ", "sampannaḥ"], ["yavāḥ", "sampannāḥ"]] ∧
    barley true .nom ["sampann"] = [["yavaḥ", "sampannaḥ"]] ∧
    ["yavaḥ", "sampannāḥ"] ∉ barley false .nom ["sampann"] := by decide +kernel

end Panini.Derivation.LupAgreement
