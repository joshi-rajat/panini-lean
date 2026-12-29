import Panini.Batch.B007
import Panini.Batch.B008
import Panini.Batch.B023
import Panini.Batch.B031
import Panini.Batch.B054
import Panini.Batch.B159
import Panini.Batch.B166
import Panini.Batch.B175
import Panini.Grammar.Paradigm

/-!
# From the action reading to an inflected neuter noun

The comparison is between kta and lyuṭ under 3.3.114–116. We adopt
B054's intransitive reading of action kta. The exemplars are intransitive
has (laugh), and transitive pac (cook), likh (write), bhuj (eat).
Only has reaches the seṭ kta path. The lexical readings and the absence
of a further iṭ restriction there are inputs. We do not classify roots,
infer semantic roles, assign accent, or derive participles.

The rice scenario models the compulsory combination in the example
odanabhojana. A free request returns the head noun alone. The compound
request tests only the specific obligation in 3.3.116 and 2.2.19. Its
failure leaves other possible compounds open. No aluk or internal sandhi
change is needed between odana and bhojana. We assume ordinary inflection
of the final member in this example. Grammar.Paradigm is used on the
simple head alone, preserving its alternatives before the unchanged left
member is restored. The outside count is a count of actions.

Readings, contrasts and examples
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.114.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.115.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.116.htm
* https://sanskritbhasi.blogspot.com/2018/09/blog-post_43.html (874, hasita and hasana)
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
* https://sanskritvidya.com/panini/7/3/86
-/

namespace Panini.Derivation.ActionNoun

open Batch Grammar Integration

inductive Root where
  | has | pac | likh | bhuj
  deriving DecidableEq, Repr

def Root.transitive : Root → Bool
  | .has => false
  | _ => true

inductive Scene where
  | simple (root : Root)
  | rice (e : B054.Encounter)
  deriving DecidableEq, Repr

def Scene.root : Scene → Root
  | .simple r => r
  | .rice _ => .bhuj

inductive Mode where
  | free | compound
  deriving DecidableEq, Repr

/-- An object that gives the agent bodily pleasure through contact
supplies the upapada. The selected head is a declinable kṛt. -/
def compound? : Scene → Option (B023.Kind × B023.Force)
  | .simple _ => none
  | .rice e =>
    if B054.mustJoin .lyut .neuter .action e then
      B023.analyze (.upapada .declinableKrt)
    else none

def route (q : Scene) : Mode :=
  if compound? q = some (.tatpurusa, .required) then .compound else .free

def proposals (q : Scene) (m : Mode) : List B054.Affix :=
  match q with
  | .simple r =>
    if m == .free then B054.regular .neuter .action r.transitive else []
  | .rice e =>
    if m == .compound && (compound? q).isNone then []
    else B054.permitted .neuter .action q.root.transitive e (m == .compound)

inductive Suffix where
  | kta | lyut
  deriving DecidableEq, Repr

def decode? : B054.Affix → Option Suffix
  | .kta => some .kta
  | .lyut => some .lyut
  | _ => none

def choices (q : Scene) (m : Mode) : List Suffix := (proposals q m).filterMap decode?

-- coverage: 3.3.116 | obligatory_iff | Identify the object, contact, identity and bodily pleasure conditions on the rice scenario.
-- coverage: 2.2.19 | obligatory_iff | Only that conjunction supplies this compulsory upapada tatpuruṣa with a declinable kṛt head.
-- connects: Panini.Batch.B054 | Panini.Batch.B023 | obligatory_iff | Pass the semantic condition to the compound analysis and recover precisely when a compulsory compound results.
theorem obligatory_iff (e : B054.Encounter) :
    route (.rice e) = .compound ↔
      e.dependent = .object ∧ e.contact = true ∧ e.experiencer = e.agent ∧
      e.result = .bodily := by
  simp [route, compound?, B023.upapada_boundary.1, B054.mustJoin, and_assoc]

-- coverage: 3.3.114 | selection | Under the intransitive reading only laughing permits action kta here.
-- coverage: 3.3.115 | selection | Neuter action lyuṭ survives alongside kta for has and alone for the three transitive readings on the licensed route.
theorem selection (q : Scene) (m : Mode) :
    choices q m = if m = route q then
        if q.root = .has then [.kta, .lyut] else [.lyut]
      else [] := by
  cases q with
  | simple r => cases r <;> cases m <;> rfl
  | rice e =>
    cases h : B054.mustJoin .lyut .neuter .action e <;> cases m <;>
      simp [choices, proposals, route, compound?, B023.upapada_boundary.1, Scene.root,
        Root.transitive, B054.permitted, B054.regular, h, decode?]

theorem selected_iff (q : Scene) (m : Mode) (a : Suffix) :
    a ∈ choices q m ↔ m = route q ∧ (a = .lyut ∨ q.root = .has) := by
  rw [selection]
  cases a <;> split <;> simp_all <;> split <;> simp_all

/-- The conversion to two constructors does not silently discard any
alternative or introduce an extra one. -/
theorem proposals_preserved (q : Scene) (m : Mode) :
    (choices q m).map (fun a => if a = .kta then B054.Affix.kta else .lyut) =
      proposals q m := by
  cases q with
  | simple r => cases r <;> cases m <;> rfl
  | rice e =>
    cases h : B054.mustJoin .lyut .neuter .action e <;> cases m <;>
      simp [choices, proposals, compound?, B023.upapada_boundary.1, Scene.root,
        Root.transitive, B054.permitted, B054.regular, h, decode?]

/-! ## From an affix identity to its exponent

B008 handles regular initial and final markers. As in B159, nasalization
of the glide in yu is a separate lexical feature for 7.1.1. The u itself
is not an independently elided nasal vowel. After stripping the consonant
markers we use SLP1. All surviving suffix phones have the same single
character in SLP1 and IAST.
-/

def citation : Suffix → List B008.Phone
  | .kta => [.c (.stop .velar .voiceless), .c (.stop .dental .voiceless), B008.oral .a]
  | .lyut => [.c .l, .c .y, B008.oral .u, .c (.stop .retroflex .voiceless)]

def residue (a : Suffix) : List B008.Phone :=
  B008.surface (.affix false false) (citation a)

private def letter? : B008.Phone → Option Char
  | .c (.stop .dental .voiceless) => some 't'
  | .c .y => some 'y'
  | .v .a _ false => some 'a'
  | .v .u _ false => some 'u'
  | _ => none

def visible (a : Suffix) := (residue a).filterMap letter?

def expanded (a : Suffix) := B159.glideAffix (a == .lyut) (visible a)

def tokens (a : Suffix) := (expanded a).map String.singleton

def exponent (a : Suffix) : List Char :=
  let xs := tokens a
  (B166.place (B166.usualIt .ardha xs) xs).flatMap String.data

-- coverage: 1.3.3 | suffix_stages | Final ṭ of lyuṭ is lost in the non-inflectional affix analysis.
-- coverage: 1.3.8 | suffix_stages | The initial k of kta and l of lyuṭ are markers.
-- coverage: 1.3.9 | suffix_stages | The consonant-marker pass leaves ta and yu with both surviving sounds accounted for.
-- coverage: 7.1.1 | suffix_stages | The marked yu of lyuṭ becomes ana while ta remains unchanged.
-- coverage: 7.2.35 | suffix_stages | In these ārdhadhātuka paths the default inserts i before ta on seṭ has, leaving vowel-initial ana unchanged.
-- connects: Panini.Batch.B008 | Panini.Batch.B159 | suffix_stages | The two overt survivors of each marker pass feed the flagged yu substitution without dropping another phone.
-- connects: Panini.Batch.B159 | Panini.Batch.B166 | suffix_stages | Test the actual tokenized expansion for val onset before placing iṭ.
theorem suffix_stages (a : Suffix) :
    (visible a).length = (residue a).length ∧
    visible a = (if a = .kta then "ta" else "yu").data ∧
    expanded a = (if a = .kta then "ta" else "ana").data ∧
    (B166.usualIt .ardha (tokens a) = .i ↔ a = .kta) ∧
    exponent a = (if a = .kta then "ita" else "ana").data := by
  cases a <;> decide

def Root.phones : Root → List Char
  | .has => "has".data
  | .pac => "pac".data
  | .likh => "liK".data
  | .bhuj => "Buj".data

def gradeInput (a : Suffix) : B175.Affix :=
  { kind := .ardha
    first := (exponent a).head (by cases a <;> decide)
    rest := (exponent a).tail
    mark := if a = .kta then .kit else .free }

def graded (r : Root) (a : Suffix) : List Char :=
  B175.regular r.phones .simple (gradeInput a)

/-- Interpret the only two aspirate codes in this small root inventory.
The pre-final vowels on the two eligible roots are single SLP1 phones. -/
def spell (xs : List Char) : String :=
  String.join (xs.map fun c =>
    match c with | 'K' => "kh" | 'B' => "bh" | _ => String.singleton c)

/-- Low-level realization. The public noun generator below calls this
only on alternatives admitted by `choices`. -/
def headStem (r : Root) (a : Suffix) : String :=
  spell (graded r a ++ (gradeInput a).text)

-- coverage: 7.3.86 | light_grade | Guṇa of the short penultimate ik with lyuṭ before one final consonant, including aspirates as single sounds.
-- connects: Panini.Batch.B166 | Panini.Batch.B175 | light_grade | Use the overt exponent after iṭ placement as the grading affix while retaining its original marker status.
theorem light_grade (a : Suffix) (xs : List Char) (v c : Char)
    (hv : v ∈ B175.shortIk) (hc : c ∈ B175.consonants) :
    (gradeInput a).text = exponent a ∧
    ((gradeInput a).openGrade = true ↔ a = .lyut) ∧
    (a = .lyut → B175.regular (xs ++ [v,c]) .simple (gradeInput a) =
      xs ++ B175.guna v ++ [c]) := by
  refine ⟨by cases a <;> rfl, by cases a <;> decide, ?_⟩
  rintro rfl
  exact (B175.lightAndPuk xs v c (gradeInput .lyut) (by decide)
    (by simpa using hv) (by simpa using hc)).1

theorem grade_iff (r : Root) (a : Suffix) :
    graded r a ≠ r.phones ↔ a = .lyut ∧ (r = .likh ∨ r = .bhuj) := by
  cases r <;> cases a <;> decide

-- connects: Panini.Batch.B054 | Panini.Batch.B175 | head_stems | Only the selected suffixes pass to grading and joining, including both has alternatives.
theorem head_stems :
    [Root.has, .pac, .likh, .bhuj].map (fun r =>
      (choices (.simple r) .free).map (headStem r)) =
        [["hasita", "hasana"], ["pacana"], ["lekhana"], ["bhojana"]] := by decide

/-! ## A free head versus the compulsory rice compound

In the two-word case the phrase itself is not an inflectional stem. In
the compound case both stems are internal and the nominal ending on
odana disappears. Any internal sup coordinate gives the same result.
The affix of the whole action noun is chosen separately below.
-/

def pair : Mode → B007.Formation
  | .free => .phrase .simple (.krt .root)
  | .compound => .compound .simple (.krt .root)

def objectEnding (m : Mode) (c : B031.Case) (n : B031.Num) : B031.Action :=
  let site := if B007.isStem (pair m) then B031.Site.inPratipadika else .independent
  B031.internal site (.sup c n)

-- coverage: 1.2.46 | pair_iff | A simple nominal and the kṛt head together count as one stem only on the compound route.
-- connects: Panini.Batch.B023 | Panini.Batch.B007 | pair_iff | The upapada decision determines whether the pair passes the nominal stem test.
theorem pair_iff (e : B054.Encounter) :
    B007.isStem (pair (route (.rice e))) = true ↔
      compound? (.rice e) = some (.tatpurusa, .required) := by
  unfold route
  split <;> simp_all [pair, B007.isStem]

-- coverage: 2.4.71 | object_loss_iff | In the compulsory compound any internal nominal ending of odana has luk, with no aluk exception.
-- connects: Panini.Batch.B007 | Panini.Batch.B031 | object_loss_iff | Stem designation controls the site of the original dependent ending.
-- connects: Panini.Batch.B054 | Panini.Batch.B031 | object_loss_iff | The contact condition predicts loss of an internal sup, independently of its citation and number.
theorem object_loss_iff (e : B054.Encounter) (c : B031.Case) (n : B031.Num) (x : String) :
    (objectEnding (route (.rice e)) c n).visible x = [] ↔
      e.dependent = .object ∧ e.contact = true ∧ e.experiencer = e.agent ∧
      e.result = .bodily := by
  rw [← obligatory_iff]
  cases route (.rice e) <;> simp [objectEnding, pair, B007.isStem, B031.internal,
    B031.Action.visible]

/-- In a free request the dependent lies outside the word being generated.
The illustrative internal accusative slot can be replaced by any other. -/
def left : Mode → String
  | .free => ""
  | .compound => "odana" ++ String.join ((objectEnding .compound .acc .sg).visible "am")

def stems (q : Scene) (m : Mode) : List (Suffix × String) :=
  (choices q m).map fun a => (a, left m ++ headStem q.root a)

theorem stem_iff (q : Scene) (m : Mode) (a : Suffix) (x : String) :
    (a, x) ∈ stems q m ↔ m = route q ∧ (a = .lyut ∨ q.root = .has) ∧
      x = left m ++ headStem q.root a := by
  cases a <;> simp [stems, selected_iff, and_assoc, eq_comm]

-- connects: Panini.Batch.B054 | Panini.Batch.B023 | rice_stems | The two routes for the same root and semantic input are complementary in this compulsory-compound fragment.
theorem rice_stems (e : B054.Encounter) :
    let forced := e.dependent = .object ∧ e.contact = true ∧ e.experiencer = e.agent ∧
      e.result = .bodily
    stems (.rice e) .free = (if forced then [] else [(.lyut, "bhojana")]) ∧
    stems (.rice e) .compound = (if forced then [(.lyut, "odanabhojana")] else []) := by
  simp only [stems, selection, ← obligatory_iff]
  cases route (.rice e) <;> exact ⟨rfl, rfl⟩

/-! ## External inflection and counting all paths -/

open B063 (Case Count)

def outputs (r : Root) (a : Suffix) (c : Case) (k : Nat) : List String :=
  (Paradigm.derive? (headStem r a) .neuter c k).toList.flatten

def derive (q : Scene) (m : Mode) (c : Case) (k : Nat) : List (Suffix × String) :=
  (choices q m).flatMap fun a =>
    (outputs q.root a c k).map (fun word => (a, left m ++ word))

private theorem accepted (r : Root) (a : Suffix) :
    ∃ b, Retroflex.base? (headStem r a) = some b := by
  apply Option.isSome_iff_exists.mp
  cases r <;> cases a <;> decide

private theorem output_count (r : Root) (a : Suffix) (c : Case) (k : Nat) :
    (outputs r a c k).length =
      if k = 0 then 0 else if c = .abl ∧ k = 1 then 2 else 1 := by
  obtain ⟨b, hb⟩ := accepted r a
  rw [outputs, Paradigm.count_forms hb]
  split
  · rfl
  · split
    · simp_all [Paradigm.alternatives]
    · split <;> simp_all [Paradigm.alternatives]

-- connects: Panini.Batch.B054 | Panini.Grammar.Paradigm | derive_length | Count every path, including both independent derivations for has and both pause realizations of each ablative singular.
theorem derive_length (q : Scene) (m : Mode) (c : Case) (k : Nat) :
    (derive q m c k).length =
      if m ≠ route q ∨ k = 0 then 0
      else (if q.root = .has then 2 else 1) * (if c = .abl ∧ k = 1 then 2 else 1) := by
  rw [derive, selection]
  by_cases h : m = route q
  · by_cases hk : k = 0 <;> by_cases hr : q.root = .has <;>
      simp [h, hk, hr, output_count, Nat.two_mul]
  · simp [h]

theorem derive_nonempty_iff (q : Scene) (m : Mode) (c : Case) (k : Nat) :
    derive q m c k ≠ [] ↔ m = route q ∧ k ≠ 0 := by
  rw [← List.length_pos_iff, derive_length]
  split
  · rename_i h
    rcases h with h | h <;> simp [h]
  · split <;> split <;> simp_all

/-! ## Recovering derivation paths from the surface

The scene and mode are given. Strip only the predicted left member and
check the affix and the case-number readings against the remaining head.
The inverse statement retains syncretism and both pause spellings.
-/

def strip (m : Mode) (word : String) : Option String :=
  let body := String.mk (word.data.drop (left m).data.length)
  if word = left m ++ body then some body else none

theorem strip_iff (m : Mode) (word head : String) :
    strip m word = some head ↔ word = left m ++ head := by
  constructor
  · simp only [strip]
    split
    · rename_i h
      intro e
      rw [← Option.some.inj e]
      exact h
    · simp
  · rintro rfl
    simp [strip, String.data_append]

def analyze (q : Scene) (m : Mode) (word : String) : List (Suffix × Case × Count) :=
  (choices q m).flatMap fun a => (strip m word).toList.flatMap fun body =>
    (Paradigm.analyze (headStem q.root a) .neuter body).map (a, ·)

private theorem mem_outputs (r : Root) (a : Suffix) (c : Case) (k : Nat) (h : String) :
    h ∈ outputs r a c k ↔ ∃ n, NumberCase.number? k = some n ∧
      (c,n) ∈ Paradigm.analyze (headStem r a) .neuter h := by
  rw [← Paradigm.derive_inverse_iff]
  simp [outputs]

-- connects: Panini.Batch.B054 | Panini.Grammar.Paradigm | inverse_iff | Recover an allowed action suffix together with every matching inflection under the same semantic conditions.
theorem inverse_iff (q : Scene) (m : Mode) (c : Case) (k : Nat) (a : Suffix) (word : String) :
    (a, word) ∈ derive q m c k ↔ ∃ n, NumberCase.number? k = some n ∧
      (a, c, n) ∈ analyze q m word := by
  simp only [derive, analyze, List.mem_flatMap, List.mem_map, Prod.mk.injEq,
    Option.mem_toList, Option.mem_def, strip_iff]
  constructor
  · rintro ⟨_, ha, body, hb, rfl, rfl⟩
    obtain ⟨n, hn, hm⟩ := (mem_outputs _ _ _ _ _).mp hb
    exact ⟨n, hn, _, ha, body, rfl, (_, n), hm, rfl, rfl⟩
  · rintro ⟨n, hn, _, ha, body, rfl, _, hm, rfl, rfl⟩
    exact ⟨_, ha, body, (mem_outputs _ _ _ _ _).mpr ⟨n, hn, hm⟩, rfl, rfl⟩

theorem analyze_iff (q : Scene) (m : Mode) (word : String) (a : Suffix) (c : Case) (n : Count) :
    (a, c, n) ∈ analyze q m word ↔ a ∈ choices q m ∧ ∃ body, strip m word = some body ∧
      (c,n) ∈ Paradigm.analyze (headStem q.root a) .neuter body := by
  simp [analyze]
  constructor
  · rintro ⟨_, ha, b, hs, hb, rfl⟩
    exact ⟨ha, b, hs, hb⟩
  · rintro ⟨ha, b, hs, hb⟩
    exact ⟨_, ha, b, hs, hb, rfl⟩

private theorem laughing {a : Suffix} {c : Case} {n : Count} {body : String}
    (h : (c, n) ∈ Paradigm.analyze (headStem .has a) .neuter body) :
    ∃ t, body = (if a = .kta then "hasit" else "hasan") ++ t := by
  have hb : Retroflex.base? (headStem .has a) =
      some (if a = .kta then "hasit" else "hasan") := by cases a <;> decide
  simp only [Paradigm.analyze, hb, Paradigm.mem_search_iff, Paradigm.forms,
    List.mem_map] at h
  obtain ⟨t, _, rfl⟩ := h
  exact ⟨t, rfl⟩

/-- No two suffixes have a common surface spelling on any supported
reading, even with different inflectional coordinates. -/
theorem suffix_unique {q : Scene} {m : Mode} {word : String}
    {a a' : Suffix} {c c' : Case} {n n' : Count}
    (h : (a,c,n) ∈ analyze q m word) (h' : (a',c',n') ∈ analyze q m word) : a = a' := by
  obtain ⟨ha, b, hs, hb⟩ := (analyze_iff ..).mp h
  obtain ⟨ha', b', hs', hb'⟩ := (analyze_iff ..).mp h'
  have he : b = b' := Option.some.inj (hs.symm.trans hs')
  subst b'
  by_cases hr : q.root = .has
  · rw [hr] at hb hb'
    obtain ⟨u, hu⟩ := laughing hb
    obtain ⟨v, hv⟩ := laughing hb'
    have eq := congrArg (fun w : String => w.data[3]?) (hu.symm.trans hv)
    cases a <;> cases a' <;> try rfl
    · exact False.elim ((by decide : some 'i' ≠ some 'a') eq)
    · exact False.elim ((by decide : some 'a' ≠ some 'i') eq)
  · exact (((selected_iff ..).mp ha).2.resolve_right hr).trans
      (((selected_iff ..).mp ha').2.resolve_right hr).symm

-- connects: Panini.Batch.B054 | Panini.Grammar.Paradigm | readings_iff | All remaining ambiguity is exactly the neuter inflectional ambiguity of the uniquely recovered action suffix.
theorem readings_iff {q : Scene} {m : Mode} {word : String}
    {a : Suffix} {c : Case} {n : Count} (h : (a,c,n) ∈ analyze q m word)
    (a' : Suffix) (c' : Case) (n' : Count) :
    (a',c',n') ∈ analyze q m word ↔ a' = a ∧ (c',n') ∈ Paradigm.readings .neuter c n := by
  obtain ⟨ha, body, hs, hm⟩ := (analyze_iff ..).mp h
  obtain ⟨base, hb⟩ := accepted q.root a
  have hf : body ∈ Paradigm.forms base .neuter c n := by
    simpa [Paradigm.analyze, hb, Paradigm.mem_search_iff] using hm
  have he := Paradigm.analyze_exact hb hf
  constructor
  · intro h'
    have eq := suffix_unique h' h
    subst a'
    obtain ⟨_, other, ho, hm'⟩ := (analyze_iff ..).mp h'
    have eq : other = body := Option.some.inj (ho.symm.trans hs)
    subst other
    exact ⟨rfl, he ▸ hm'⟩
  · rintro ⟨rfl, h'⟩
    exact (analyze_iff ..).mpr ⟨ha, body, hs, he.symm ▸ h'⟩

/-! ## Checked contrasts -/

def pleasant : B054.Encounter := ⟨.object, true, 5, 5, .bodily⟩

theorem simple_examples :
    derive (.simple .has) .free .nom 1 = [(.kta, "hasitam"), (.lyut, "hasanam")] ∧
    derive (.simple .has) .free .abl 1 =
      [(.kta, "hasitāt"), (.kta, "hasitād"), (.lyut, "hasanāt"), (.lyut, "hasanād")] ∧
    derive (.simple .likh) .free .gen 4 = [(.lyut, "lekhanānām")] ∧
    derive (.simple .pac) .free .instr 2 = [(.lyut, "pacanābhyām")] ∧
    derive (.simple .pac) .free .nom 0 = [] := by decide +kernel

theorem compound_examples :
    derive (.rice pleasant) .compound .nom 1 = [(.lyut, "odanabhojanam")] ∧
    derive (.rice pleasant) .free .nom 1 = [] ∧
    derive (.rice {pleasant with experiencer := 6}) .free .nom 1 = [(.lyut, "bhojanam")] ∧
    derive (.rice {pleasant with result := .mental}) .compound .nom 1 = [] ∧
    derive (.rice {pleasant with contact := false}) .free .loc 2 =
      [(.lyut, "bhojanayoḥ")] := by decide +kernel

theorem inverse_examples :
    analyze (.simple .has) .free "hasane" =
      [(.lyut,.nom,.du), (.lyut,.acc,.du), (.lyut,.loc,.sg)] ∧
    analyze (.simple .has) .free "hasitād" = [(.kta,.abl,.sg)] ∧
    analyze (.simple .likh) .free "likhanam" = [] ∧
    analyze (.rice pleasant) .compound "bhojanam" = [] ∧
    analyze (.rice pleasant) .compound "odanabhojanam" =
      [(.lyut,.nom,.sg), (.lyut,.acc,.sg)] := by decide +kernel

end Panini.Derivation.ActionNoun
