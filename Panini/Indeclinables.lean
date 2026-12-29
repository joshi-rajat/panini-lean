import Panini.Table

/-!
# Designations in Aṣṭādhyāyī 1.1.37–45

The inputs are linguistic analyses. In particular, membership of a gaṇa, the
identity of an affix, and the scope of an optional rule come from the caller.
Sound tests use the literal Śivasūtra table in `Panini.Table`.

Sources below refer to the Kāśikā on each rule unless otherwise indicated.
The numbering and sūtra texts follow the project's 3983-entry recension.
The whole passage is also available at
https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/प्रथमः_पादः
-/

namespace Panini.Indeclinables

-- coverage: 1.1.37 | lexicalAvyaya_iff | Caller supplies svarādi and contextual nipāta membership.
-- coverage: 1.1.38 | unlisted_taddhita | Compares default singular and full three-number paradigms.
-- coverage: 1.1.39 | mej_iff | Tests the realized kṛt ending for m or a member of eC.
-- coverage: 1.1.40 | krtAvyaya_iff | Tests identity of ktvā, tosun and kasun in a licensed derivation.
-- coverage: 1.1.41 | unlisted_compound | Classifies an already analysed compound by its outer type.
-- coverage: 1.1.42 | neuter_iff_shi | Recognizes the short-vowel śi substitute at the current stage.
-- coverage: 1.1.43 | sup_iff | The first five sup slots qualify for non-neuters.
-- coverage: 1.1.44 | mem_vibhasa_iff | Uses a supplied scope and a deterministic prior decision.
-- coverage: 1.1.45 | samprasarana_iff | Computes the four yaṆ to ik pairs at a selected site.

/-!
## Avyaya

1.1.37 स्वरादिनिपातमव्ययम्
https://avg-sanskrit.org/sutras/1-1-37.html
Lexical keys identify disambiguated uses. For instance, a nipāta must have
been identified in context. The lists can overlap with the morphological
classes, as noted on 1.1.41. No closed inventory of svarādi is assumed.
-/

structure Lexicon where
  svaradi : List String
  nipata : List String
  deriving Repr

def lexicalAvyaya (lex : Lexicon) (key : String) : Bool :=
  lex.svaradi.contains key || lex.nipata.contains key

theorem lexicalAvyaya_iff (lex : Lexicon) (key : String) :
    lexicalAvyaya lex key = true ↔ key ∈ lex.svaradi ∨ key ∈ lex.nipata := by
  simp [lexicalAvyaya]

/-!
1.1.38 तद्धितश्चासर्वविभक्तिः
https://avg-sanskrit.org/sutras/1-1-38.html
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.38.htm
The Nyāsa and Bālamanoramā explain the contrast in terms of the three
numbers. These are profiles of the **derived stem** before elision. We
restrict the input to the two paradigms illustrated by tatra and aupagava.
Default singular presupposes absence of number. Defective paradigms and
disputed extensions requiring the vārttika's enumeration are out of scope.
-/

inductive NumberProfile where
  | defaultSingular | allThree
  deriving DecidableEq, Repr

/-!
1.1.39 कृन्मेजन्तः
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.39.htm
1.1.40 क्त्वातोसुन्कसुनः
https://avg-sanskrit.org/sutras/1-1-40.html
The three named affixes are identified in the derivation. For any other
kṛt, supply its own sounds after removal of markers, before any subsequent
inflection or external sandhi. A zero realization supplies no final sound.
The two Vedic affixes presuppose a context licensing their use.
-/

inductive Krt where
  | ktva | tosun | kasun
  | other (realization : List Sound)
  deriving DecidableEq, Repr

def mej (xs : List Sound) : Bool :=
  match xs.getLast? with
  | none => false
  | some x => decide (x = .m ∨ x ∈ decode .e 4)

theorem mej_iff (xs : List Sound) :
    mej xs = true ↔ ∃ x, xs.getLast? = some x ∧ x ∈ [.m, .e, .o, .ai, .au] := by
  have ec : decode .e 4 = [.e, .o, .ai, .au] := by decide
  cases h : xs.getLast? <;> simp [mej, h, ec]

def krtAvyaya : Krt → Bool
  | .ktva | .tosun | .kasun => true
  | .other xs => mej xs

theorem krtAvyaya_iff (k : Krt) :
    krtAvyaya k = true ↔
      k = .ktva ∨ k = .tosun ∨ k = .kasun ∨
      ∃ xs x, k = .other xs ∧ xs.getLast? = some x ∧ x ∈ [.m, .e, .o, .ai, .au] := by
  cases k <;> simp [krtAvyaya, mej_iff]

/-!
1.1.41 अव्ययीभावश्च
https://avg-sanskrit.org/sutras/1-1-41.html
The analysis records the outermost formation. An indeclinable member of a
larger compound does not by itself confer this designation on the whole.
The Kāśikā restricts downstream effects in certain contexts. This classifier
assigns the designation only and makes no universal claim about elision.
-/

inductive Compound where
  | avyayibhava | tatpurusa | bahuvrihi | dvandva
  deriving DecidableEq, Repr

inductive Formation where
  | simple
  | taddhita (profile : NumberProfile)
  | krt (affix : Krt)
  | compound (kind : Compound)
  deriving DecidableEq, Repr

def derivedAvyaya : Formation → Bool
  | .taddhita .defaultSingular | .compound .avyayibhava => true
  | .krt k => krtAvyaya k
  | _ => false

def avyaya (lex : Lexicon) (key : String) (form : Formation) : Bool :=
  lexicalAvyaya lex key || derivedAvyaya form

/-- All lexical and morphological grounds remain available independently. -/
theorem avyaya_iff (lex : Lexicon) (key : String) (form : Formation) :
    avyaya lex key form = true ↔
      (key ∈ lex.svaradi ∨ key ∈ lex.nipata) ∨
      form = .taddhita .defaultSingular ∨ form = .compound .avyayibhava ∨
      ∃ k, form = .krt k ∧ krtAvyaya k = true := by
  rw [avyaya, Bool.or_eq_true, lexicalAvyaya_iff]
  cases form with
  | taddhita p => cases p <;> simp [derivedAvyaya]
  | compound c => cases c <;> simp [derivedAvyaya]
  | simple | krt => simp [derivedAvyaya]

theorem avyaya_of_lexical {lex : Lexicon} {key : String}
    (h : key ∈ lex.svaradi ∨ key ∈ lex.nipata) (form : Formation) :
    avyaya lex key form = true :=
  (avyaya_iff ..).2 (.inl h)

theorem unlisted_taddhita {lex : Lexicon} {key : String}
    (hs : key ∉ lex.svaradi) (hn : key ∉ lex.nipata) (p : NumberProfile) :
    avyaya lex key (.taddhita p) = true ↔ p = .defaultSingular := by
  simp [avyaya_iff, hs, hn]

theorem unlisted_compound {lex : Lexicon} {key : String}
    (hs : key ∉ lex.svaradi) (hn : key ∉ lex.nipata) (c : Compound) :
    avyaya lex key (.compound c) = true ↔ c = .avyayibhava := by
  simp [avyaya_iff, hs, hn]

/-- A small sample of lexical keys from the Kāśikā. -/
def sampleLexicon : Lexicon := ⟨["svar", "antar", "prātar", "punar"], ["ca", "vā", "eva"]⟩

theorem avyaya_examples :
    avyaya sampleLexicon "punar" .simple = true ∧
    avyaya sampleLexicon "ca" .simple = true ∧
    avyaya sampleLexicon "eka" .simple = false ∧
    avyaya sampleLexicon "tatra" (.taddhita .defaultSingular) = true ∧
    avyaya sampleLexicon "aupagava" (.taddhita .allThree) = false ∧
    avyaya sampleLexicon "dātum" (.krt (.other [.t, .u, .m])) = true ∧
    avyaya sampleLexicon "jīvase" (.krt (.other [.a, .s, .e])) = true ∧
    avyaya sampleLexicon "kṛta" (.krt (.other [.t, .a])) = false ∧
    avyaya sampleLexicon "kṛtvā" (.krt .ktva) = true ∧
    avyaya sampleLexicon "udetoḥ" (.krt .tosun) = true ∧
    avyaya sampleLexicon "visṛpaḥ" (.krt .kasun) = true ∧
    avyaya sampleLexicon "upāgni" (.compound .avyayibhava) = true ∧
    avyaya sampleLexicon "rājapuruṣa" (.compound .tatpurusa) = false := by decide

/-!
## Sarvanāmasthāna

1.1.42 शि सर्वनामस्थानम्
https://avg-sanskrit.org/sutras/1-1-42.html
1.1.43 सुडनपुंसकस्य
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.43.htm

The input is an affix at the current stage. The short-vowel substitute śi
is distinct from śī. The restriction to non-neuters applies to suṬ alone.
We identify the 21 underlying sup affixes by case and number, preserving
the difference between au and auṬ despite their coincident visible forms.
-/

inductive Gender where
  | masculine | feminine | neuter
  deriving DecidableEq, Repr

inductive NominalCase where
  | nominative | accusative | instrumental | dative | ablative | genitive | locative
  deriving DecidableEq, Repr

inductive Number where
  | singular | dual | plural
  deriving DecidableEq, Repr

structure Slot where
  caseName : NominalCase
  number : Number
  deriving DecidableEq, Repr

/-- su, au, jas, am, auṬ, in that order. -/
def sut : List Slot :=
  [⟨.nominative, .singular⟩, ⟨.nominative, .dual⟩, ⟨.nominative, .plural⟩,
   ⟨.accusative, .singular⟩, ⟨.accusative, .dual⟩]

theorem mem_sut_iff (s : Slot) :
    s ∈ sut ↔ s.caseName = .nominative ∨
      (s.caseName = .accusative ∧ s.number ≠ .plural) := by
  rcases s with ⟨c, n⟩
  cases c <;> cases n <;> decide

inductive Ending where
  | shi
  | sup (slot : Slot)
  | other
  deriving DecidableEq, Repr

def sarvanamasthana (g : Gender) : Ending → Bool
  | .shi => true
  | .sup s => decide (g ≠ .neuter ∧ s ∈ sut)
  | .other => false

theorem neuter_iff_shi (e : Ending) :
    sarvanamasthana .neuter e = true ↔ e = .shi := by
  cases e <;> simp [sarvanamasthana]

theorem sup_iff (g : Gender) (s : Slot) :
    sarvanamasthana g (.sup s) = true ↔ g ≠ .neuter ∧
      (s.caseName = .nominative ∨ (s.caseName = .accusative ∧ s.number ≠ .plural)) := by
  simp [sarvanamasthana, mem_sut_iff]

/-- Demonstration input for 1.1.42, using the neuter jas/śas replacement
described at https://avg-sanskrit.org/sutras/7-1-20.html . This projection
tracks just that one replacement, leaving all other sup identities intact. -/
def shiStage : Gender → Slot → Ending
  | .neuter, ⟨.nominative, .plural⟩
  | .neuter, ⟨.accusative, .plural⟩ => .shi
  | _, s => .sup s

/-- In the neuter both plurals acquire the name, including śas outside suṬ.
In the other two genders exactly the original five qualify. -/
theorem after_shi_iff (g : Gender) (s : Slot) :
    sarvanamasthana g (shiStage g s) = true ↔
      if g = .neuter then
        s.number = .plural ∧ (s.caseName = .nominative ∨ s.caseName = .accusative)
      else s ∈ sut := by
  rcases s with ⟨c, n⟩
  cases g <;> cases c <;> cases n <;> decide

theorem accusative_plural_contrast :
    let shas : Slot := ⟨.accusative, .plural⟩
    sarvanamasthana .neuter (.sup shas) = false ∧
    sarvanamasthana .neuter (shiStage .neuter shas) = true ∧
    sarvanamasthana .masculine (shiStage .masculine shas) = false := by decide

/-!
## Vibhāṣā and samprasāraṇa

1.1.44 न वेति विभाषा
https://avg-sanskrit.org/sutras/1-1-44.html
The Kāśikā and Bālamanoramā read na before vā. At a site in scope,
first cancel any earlier obligation, then allow the operation as an
alternative. Thus even a mixed domain (ubhayatra) has both branches at
each site. Here true means to perform the specified operation, which
could itself be a prohibition. The prior decision is deterministic.
-/

def vibhasa (inScope prior : Bool) : List Bool :=
  let afterNa := prior && !inScope
  if inScope then [afterNa, true] else [afterNa]

theorem vibhasa_in_scope (prior : Bool) : vibhasa true prior = [false, true] := by
  cases prior <;> rfl

theorem vibhasa_outside (prior : Bool) : vibhasa false prior = [prior] := by
  cases prior <;> rfl

theorem mem_vibhasa_iff (inScope prior choice : Bool) :
    choice ∈ vibhasa inScope prior ↔ inScope = true ∨ choice = prior := by
  cases inScope <;> cases choice <;> simp [vibhasa_in_scope, vibhasa_outside]

/-!
1.1.45 इग्यणः सम्प्रसारणम्
https://avg-sanskrit.org/sutras/1-1-45.html
The Kāśikā describes an ik sound in the place of a yaṆ sound. The
Bālamanoramā gives the four corresponding pairs. Zip the two decoded
intervals to record that correspondence. This computes the candidate
at a selected site. A separate rule must license the substitution.
-/

def samprasarana? (src : Sound) : Option Sound :=
  ((decode .y 6).zip (decode .i 2)).lookup src

theorem samprasarana_iff (src dst : Sound) :
    samprasarana? src = some dst ↔
      (src = .y ∧ dst = .i) ∨ (src = .v ∧ dst = .u) ∨
      (src = .r ∧ dst = .«ṛ») ∨ (src = .l ∧ dst = .«ḷ») := by
  rw [samprasarana?, «decode_yaṆ», decode_iK]
  cases src <;> simp [List.lookup, Bool.beq_eq_decide_eq, eq_comm]

theorem samprasarana_domain (src : Sound) :
    (∃ dst, samprasarana? src = some dst) ↔ src ∈ decode .y 6 := by
  simp [samprasarana_iff, «decode_yaṆ», exists_or]

theorem samprasarana_range (dst : Sound) :
    (∃ src, samprasarana? src = some dst) ↔ dst ∈ decode .i 2 := by
  simp [samprasarana_iff, decode_iK, exists_or]

theorem recover_source {src dst : Sound} (h : samprasarana? src = some dst) :
    ((decode .i 2).zip (decode .y 6)).lookup dst = some src := by
  rw [samprasarana_iff] at h
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

theorem samprasarana_injective {src₁ src₂ dst : Sound}
    (hx : samprasarana? src₁ = some dst) (hy : samprasarana? src₂ = some dst) :
    src₁ = src₂ :=
  Option.some.inj ((recover_source hx).symm.trans (recover_source hy))

/-- Combine the two definitions at one selected sound. An impossible
substitution produces no successful application branch. This models no
further vowel coalescence, accent, reduplication, or other word changes. -/
def samprasaranaChoices (inScope prior : Bool) (src : Sound) : List Sound :=
  (vibhasa inScope prior).filterMap fun applyRule =>
    if applyRule then samprasarana? src else some src

theorem mem_choices_iff (inScope prior : Bool) (src dst : Sound) :
    dst ∈ samprasaranaChoices inScope prior src ↔
      ((inScope = true ∨ prior = false) ∧ src = dst) ∨
      ((inScope = true ∨ prior = true) ∧ samprasarana? src = some dst) := by
  simp only [samprasaranaChoices, List.mem_filterMap, mem_vibhasa_iff]
  constructor
  · rintro ⟨b, h, he⟩
    cases b
    · exact .inl ⟨h.imp_right Eq.symm, Option.some.inj he⟩
    · exact .inr ⟨h.imp_right Eq.symm, he⟩
  · rintro (⟨h, rfl⟩ | ⟨h, he⟩)
    · exact ⟨false, h.imp_right Eq.symm, rfl⟩
    · exact ⟨true, h.imp_right Eq.symm, he⟩

theorem optional_pair {src dst : Sound} (h : samprasarana? src = some dst)
    (prior : Bool) : samprasaranaChoices true prior src = [src, dst] := by
  simp [samprasaranaChoices, vibhasa_in_scope, h]

theorem substitution_examples :
    samprasaranaChoices true true .v = [.v, .u] ∧
    samprasaranaChoices true false .v = [.v, .u] ∧
    samprasaranaChoices false true .v = [.u] ∧
    samprasaranaChoices false false .v = [.v] ∧
    samprasaranaChoices true true .k = [.k] ∧
    samprasarana? .y ≠ some .u := by decide

end Panini.Indeclinables
