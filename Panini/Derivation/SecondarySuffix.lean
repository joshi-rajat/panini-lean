import Panini.Batch.B063
import Panini.Batch.B112
import Panini.Batch.B113
import Panini.Batch.B114
import Panini.Batch.B115
import Panini.Batch.B116
import Panini.Batch.B177
import Panini.Grammar.Phonemes

/-!
# Which derivation underlies a visible -ka?

This is a restricted taddhita lexicon. It compares a variety, a partial
result, an own-sense derivative, and a likeness. A request specifies
one intended sense. The analyzer below can recover several analyses
when a sense is missing. The cases have different positive vocabularies.
No derivative in this projection makes no assertion about other rules.
We omit the option of paraphrase, accent and external inflection.

The Kāśikā calls 5.4.3 an exception to 5.3.69. For 5.4.5 we model the
observable absence of kan after an explicit half expression, following
B115 without deciding the separate discussion of a svārthika kan.
The short a of yava in 5.4.3 contrasts with yāva in 5.4.29. For the
ka suffixes 7.4.13 supplies the shortening test, including before kan.

Sources, Kāśikā and Nyāsa under the corresponding headings
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.69.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.3.htm
  through https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.6.htm
* https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/चतुर्थः_पादः
  at 5.4.28–33, especially
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.29.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.13.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm
-/

namespace Panini.Derivation.SecondarySuffix

open Batch

inductive Base where
  | sthula | anu | masa | isu | krsna | yava | patu | mrdu
  | brhati | avi | longYava | snata | bhinna | krta
  | lohita | kala | karka | asva | devapatha
  deriving DecidableEq, Repr

/-- The last vowel is kept separate for the ka operation. -/
def splitStem : Base → String × B177.Vowel
  | .sthula => ("sthūl", .a) | .anu => ("aṇ", .u)
  | .masa => ("māṣ", .a) | .isu => ("iṣ", .u)
  | .krsna => ("kṛṣṇ", .a) | .yava => ("yav", .a)
  | .patu => ("paṭ", .u) | .mrdu => ("mṛd", .u)
  | .brhati => ("bṛhat", .ii) | .avi => ("av", .i)
  | .longYava => ("yāv", .a) | .snata => ("snāt", .a)
  | .bhinna => ("bhinn", .a) | .krta => ("kṛt", .a)
  | .lohita => ("lohit", .a) | .kala => ("kāl", .a)
  | .karka => ("kark", .a) | .asva => ("aśv", .a)
  | .devapatha => ("devapath", .a)

def Base.key (x : Base) : String :=
  (splitStem x).1 ++ (splitStem x).2.sound

inductive Affix where
  | ka | kan | kanLup | jatiyar | ikak
  deriving DecidableEq, Repr

def kStem (x : Base) (a : B177.KAffix) : List String :=
  let (s, v) := splitStem x
  (B177.kForms [s] (.stem v) a).map String.join

/-- The sole feminine case in the sample is the covering bṛhatī.
We realize the regular ṭāp choice by replacing the final a with ā. -/
def feminine (s : String) : List String :=
  (B063.proposals .feminine (.regular s [])).filterMap fun
    | .extended t .tap => some (t.dropRight 1 ++ "ā")
    | _ => none

def kFinal (x : Base) (a : B177.KAffix) : List String :=
  if x = .brhati then (kStem x a).flatMap feminine else kStem x a

def spell (x : Base) : Affix → List String
  | .ka => kFinal x .ka
  | .kan => kFinal x .kan
  | .kanLup => [x.key]
  | .jatiyar =>
    (Grammar.Phonemes.slpToIAST? (B112.Piece.attach "" .jatiyar)).toList.map (x.key ++ ·)
  | .ikak => [B114.derive x.key .Ikak]

-- coverage: 7.4.13 | k_spelling | Both ka and kan shorten the sole long final in this inventory and leave the other finals unchanged.
-- connects: Panini.Batch.B116 | Panini.Batch.B177 | k_spelling | The short-vowel renderer agrees with direct spelling on every member except bṛhatī, which requires earlier shortening.
theorem k_spelling (x : Base) :
    kStem x .ka = kStem x .kan ∧
    (kStem x .kan = [B116.spell x.key .kan] ↔ x ≠ .brhati) ∧
    spell x .ka = spell x .kan ∧
    spell x .kan = [if x = .brhati then "bṛhatikā" else x.key ++ "ka"] := by
  cases x <;> decide

-- coverage: 5.4.6 | covering | Only bṛhatī in the covering use reaches the feminine kan form, with the metre excluded.
-- coverage: 4.1.4 | covering | After kan, the new short-a stem bṛhatika receives ṭāp in the feminine reading.
-- connects: Panini.Batch.B115 | Panini.Batch.B177 | covering | Lexical kan supplies the conditioning affix for long-ī shortening.
-- connects: Panini.Batch.B177 | Panini.Batch.B063 | covering | The shortened ka derivative supplies the a-final input to the feminine operation.
theorem covering (d : B115.Domain) :
    B115.kanChoices Base.brhati.key [] (.denotation d) = [.kan] ↔
      d = .covering ∧ kStem .brhati .kan = ["bṛhatika"] ∧
      B063.proposals .feminine (.regular "bṛhatika" []) = [.extended "bṛhatika" .tap] ∧
      spell .brhati .kan = ["bṛhatikā"] := by
  cases d <;> decide

/-! ## A general proposal and its exception -/

def kinds : List Base := [.sthula, .anu, .masa, .isu, .krsna, .yava, .patu, .mrdu]

def exception (x : Base) (d : B115.Domain) : Prop :=
  x ∈ [Base.sthula, .anu, .masa, .isu] ∨ (x = .krsna ∧ d = .sesame) ∨
    (x = .yava ∧ d = .rice)

structure Competition where
  usual : List B112.Piece
  special : List B115.Ending
  deriving DecidableEq, Repr

def propose (x : Base) (h : B112.Ending) (d : B115.Domain) : Competition :=
  if x ∈ kinds then
    ⟨B112.pieces h .particularKind, B115.kanChoices x.key [] (.variety d)⟩
  else ⟨[], []⟩

/-- A specific word cannot bypass the nominal condition. When both
prescriptions apply, the special one replaces the general proposal. -/
def Competition.resolve (c : Competition) : List Affix :=
  if .jatiyar ∈ c.usual then
    if .kan ∈ c.special then [.kan] else [.jatiyar]
  else []

-- coverage: 5.3.69 | kind_iff | The default jātīyar survives on nominal kind readings only outside the selected exception.
-- coverage: 5.4.3 | kind_iff | Kan displaces jātīyar on four bases, kṛṣṇa of sesame and yava of rice. A finite host cannot inherit that exception.
-- connects: Panini.Batch.B112 | Panini.Batch.B115 | kind_iff | Resolve the exceptional and ordinary nominal suffixes without accumulating both suffixes in a variety reading.
theorem kind_iff (x : Base) (h : B112.Ending) (d : B115.Domain) :
    ((propose x h d).resolve = [.kan] ↔ h = .sup ∧ exception x d) ∧
    ((propose x h d).resolve = [.jatiyar] ↔ h = .sup ∧ x ∈ kinds ∧ ¬ exception x d) ∧
    ((propose x h d).resolve = [] ↔ h = .tin ∨ x ∉ kinds) := by
  cases x <;> cases h <;> cases d <;> simp only [exception] <;> decide

/-- The result reading is supplied only for these kta-compatible stems.
History records actual derivational layers from inner to outer. -/
def participles : List Base := [.snata, .bhinna, .krta]

def takeKan (xs : List B115.Ending) : List Affix :=
  if .kan ∈ xs then [.kan] else []

def partialResult (x : Base) (layers : List B115.Layer) (complete : Bool)
    (modifier : Option String) : List Affix :=
  if x ∈ participles then takeKan (B115.kanChoices x.key layers (.result complete modifier))
  else []

-- coverage: 5.4.4 | partial_iff | An incomplete sampled result requires a visible outermost kta, regardless of earlier layers.
-- coverage: 5.4.5 | partial_iff | Sāmi, ardha and nema block the proposal even when the result is incomplete.
theorem partial_iff (x : Base) (layers : List B115.Layer) (complete : Bool)
    (modifier : Option String) :
    partialResult x layers complete modifier = [.kan] ↔
      x ∈ participles ∧ layers.getLast? = some .kta ∧ complete = false ∧
        modifier ∉ [some "sāmi", some "ardha", some "nema"] := by
  simp only [partialResult, takeKan, B115.kanChoices]
  split <;> simp_all

/-! ## Additional routes to the same exponent

The three sampled observations around the present time distinguish a
transient hue from a persistent one. A dyed surface can persist. Naming
a gem is a separate sense for lohita. Snāta has its own use on completion
of Vedic study, independently of any partial-result reading.
-/

def own (x : Base) (r : B116.Reading) : List Affix :=
  (B116.own x.key r).filterMap fun
    | .ka => some .ka
    | .kan => some .kan
    | _ => none

def colour (x : Base) (h : B116.Hue) : List Affix :=
  if x = .lohita ∨ x = .kala then own x (.hue h) else []

-- coverage: 5.4.30 | colour_iff | The gem use licenses lohita independent of the three hue observations.
-- coverage: 5.4.31 | colour_iff | Transient red requires its presence now and absence on both flanking observations in the undyed non-gem branch.
-- coverage: 5.4.32 | colour_iff | A dye condition permits a presently observed hue even if it persists.
-- coverage: 5.4.33 | colour_iff | Kāla inherits the transient and dyed conditions only.
theorem colour_iff (x : Base) (h : B116.Hue) :
    colour x h = [.kan] ↔
      (x = .lohita ∧ h.gem = true) ∨
      ((x = .lohita ∨ x = .kala) ∧ h.now = true ∧
        (h.dyed = true ∨ (h.before = false ∧ h.later = false))) := by
  by_cases he : x = .lohita ∨ x = .kala
  · obtain ⟨g, b, n, a, d⟩ := h
    rcases he with rfl | rfl <;> cases g <;> cases b <;> cases n <;> cases a <;>
      cases d <;> decide
  · simp [colour, (not_or.mp he).1, (not_or.mp he).2]

/-! ## Likeness and the zero realization of kan

For aśva and avi use B113's ordinary image and naming routes. The avi
image is a prediction of those general conditions. Devapatha tests the
extra lup rule even when an overt kan would otherwise be available.
The lohita and karka examples are limited to simple comparisons without
a naming or replica reading. In particular, apparent red in a crystal
is distinct from actual colour. No priority for intersections outside
these examples is asserted.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.96.htm
  through https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.101.htm
* https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः at 5.3.110
-/

def imageBases : List Base := [.asva, .avi, .devapatha]

def image (x : Base) (l : B113.Likeness) : List Affix :=
  if x ∉ imageBases then [] else
  match B113.likeness l with
  | some .lup => [.kanLup]
  | some (.overt .kan) =>
    let use := if l.replica then B114.Iva.replica else .naming
    let gs := B114.likeness (.lexical x.key) (some use) false
    if .kanLup ∈ gs.map B114.Grant.affix then [.kanLup] else [.kan]
  | _ => []

def similar (x : Base) (like : Bool) : List Affix :=
  let gs := B114.likeness (.lexical x.key) (if like then some .plain else none) false
  if .Ikak ∈ gs.map B114.Grant.affix then [.ikak] else []

def silent (x : Base) (l : B113.Likeness) : Prop :=
  x = .devapatha ∨ (l.naming = true ∧ l.human = true) ∨
    (l.replica = true ∧ l.livelihood = true ∧ l.forSale = false)

theorem image_gate (x : Base) (l : B113.Likeness) (hx : x ∈ imageBases) :
    image x l =
      if l.similar && (l.replica || l.naming) then
        if x == .devapatha || l.naming && l.human || l.replica && l.livelihood && !l.forSale
        then [.kanLup] else [.kan]
      else [] := by
  simp only [image, if_neg (show ¬ x ∉ imageBases from fun f => f hx),
    B113.likeness, Bool.or_assoc]
  cases (l.similar && (l.replica || l.naming)) with
  | false => rfl
  | true =>
    cases (l.naming && l.human || l.replica && l.livelihood && !l.forSale) with
    | true => simp
    | false =>
      simp [imageBases] at hx
      rcases hx with rfl | rfl | rfl <;> cases l.replica <;> rfl

-- coverage: 5.3.96 | image_iff | An actual replica with resemblance can supply kan, subject to the silent branches.
-- coverage: 5.3.97 | image_iff | Naming extends the test beyond replicas.
-- coverage: 5.3.98 | image_iff | A human lookalike name suppresses the visible exponent.
-- coverage: 5.3.99 | image_iff | A livelihood replica outside merchandise also loses the exponent.
-- coverage: 5.3.100 | image_iff | Devapatha adds lexical lup after licensing. Mere resemblance alone is insufficient.
-- connects: Panini.Batch.B113 | Panini.Batch.B114 | image_iff | Lexical lup changes an otherwise overt form without introducing a new resemblance licence.
theorem image_iff (x : Base) (l : B113.Likeness) (a : Affix) :
    a ∈ image x l ↔ x ∈ imageBases ∧ l.similar = true ∧
      (l.replica = true ∨ l.naming = true) ∧
      ((silent x l ∧ a = .kanLup) ∨ (¬ silent x l ∧ a = .kan)) := by
  by_cases h : x ∈ imageBases
  · rw [image_gate x l h]
    simp only [silent, h, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq, and_assoc, or_assoc, true_and]
    split
    · rename_i ok
      simp only [ok.1, ok.2, true_and]
      split <;> rename_i test <;>
        simp only [test, not_true_eq_false, not_false_eq_true, false_and, true_and,
          or_false, false_or, List.mem_singleton]
    · rename_i hbad
      rw [← and_assoc]
      simp [hbad]
  · simp [image, h]

/-! ## A common stem generator -/

inductive Request where
  | variety (host : B112.Ending) (domain : B115.Domain)
  | result (layers : List B115.Layer) (complete : Bool) (modifier : Option String)
  | denotation (d : B115.Domain)
  | unqualified
  | completionOfStudy
  | hue (h : B116.Hue)
  | representation (l : B113.Likeness)
  | simpleComparison (like : Bool)
  deriving Repr

def select (x : Base) : Request → List Affix
  | .variety h d => (propose x h d).resolve
  | .result hs c m => partialResult x hs c m
  | .denotation d => takeKan (B115.kanChoices x.key [] (.denotation d))
  | .unqualified => own x .plain
  | .completionOfStudy => if x = .snata then own x .vedicCompletion else []
  | .hue h => colour x h
  | .representation l => image x l
  | .simpleComparison b => similar x b

def forms (x : Base) (r : Request) : List String := (select x r).flatMap (spell x)

-- coverage: 5.3.110 | comparison_hue | An īkak comparison of lohita yields lauhitīka, distinct from all permitted actual-colour and gem uses.
-- connects: Panini.Batch.B114 | Panini.Batch.B116 | comparison_hue | For lohita the comparison with vowel strengthening differs from the ordinary kan output for an observed hue.
theorem comparison_hue (h : B116.Hue) :
    forms .lohita (.simpleComparison true) = ["lauhitīka"] ∧
    forms .karka (.simpleComparison true) = ["kārkīka"] ∧
    forms .lohita (.hue h) =
      if h.gem || (h.now && (h.dyed || (!h.before && !h.later))) then ["lohitaka"] else [] := by
  obtain ⟨g, b, n, l, d⟩ := h
  cases g <;> cases b <;> cases n <;> cases l <;> cases d <;> decide

-- coverage: 5.4.29 | snata_readings | The completed Vedic study reading yields snātaka independently of the partial-result licence.
-- connects: Panini.Batch.B115 | Panini.Batch.B116 | snata_readings | Two distinct readings can yield snātaka. Completion in an ordinary result blocks its route, while Vedic completion has its own licence.
theorem snata_readings (hs : List B115.Layer) (c : Bool) (m : Option String) :
    forms .snata .completionOfStudy = ["snātaka"] ∧
    forms .snata .unqualified = [] ∧
    (forms .snata (.result hs c m) = forms .snata .completionOfStudy ↔
      hs.getLast? = some .kta ∧ c = false ∧ m ∉ [some "sāmi", some "ardha", some "nema"]) := by
  refine ⟨rfl, rfl, ?_⟩
  change (partialResult .snata hs c m).flatMap _ = ["snātaka"] ↔ _
  have e := partial_iff .snata hs c m
  simp only [show Base.snata ∈ participles by decide, true_and] at e
  rw [← e]
  simp only [partialResult, show Base.snata ∈ participles by decide, if_true, takeKan]
  split <;> decide

-- coverage: 5.4.28 | avi_ambiguity | Avi in its own sense takes ka while a modeled replica takes kan with the identical audible word.
-- connects: Panini.Batch.B113 | Panini.Batch.B116 | avi_ambiguity | Two different technical suffixes converge on avika, while human naming in the image branch would suppress the exponent.
theorem avi_ambiguity :
    let replica := Request.representation {similar := true, replica := true}
    let human := Request.representation {similar := true, naming := true, human := true}
    select .avi .unqualified = [.ka] ∧ select .avi replica = [.kan] ∧
    forms .avi .unqualified = ["avika"] ∧ forms .avi replica = ["avika"] ∧
    forms .avi human = ["avi"] := by
  decide

theorem variety_controls :
    propose .krsna .sup .sesame = ⟨[.jatiyar], [.kan]⟩ ∧
    forms .krsna (.variety .sup .sesame) = ["kṛṣṇaka"] ∧
    forms .krsna (.variety .sup .other) = ["kṛṣṇajātīya"] ∧
    forms .patu (.variety .sup .other) = ["paṭujātīya"] ∧
    forms .yava (.variety .sup .rice) = ["yavaka"] ∧
    forms .longYava .unqualified = ["yāvaka"] ∧
    forms .yava .unqualified = [] ∧ forms .sthula (.variety .tin .other) = [] := by
  decide

/-! ## A finite inverse for unbounded requests

A request can contain an arbitrary derivational history. The next two
proofs replace the unbounded search by a finite inventory of suffixes,
with witnesses and no spurious entries. The inverse reports the base and
technical suffix, without asserting a unique intended sense.
-/

def inventory : Base → List Affix
  | .avi => [.ka, .kan, .kanLup]
  | .asva => [.kan, .kanLup]
  | .devapatha => [.kanLup]
  | .krsna | .yava => [.kan, .jatiyar]
  | .patu | .mrdu => [.jatiyar]
  | .lohita => [.kan, .ikak]
  | .karka => [.ikak]
  | _ => [.kan]

theorem sound (x : Base) (r : Request) : ∀ a ∈ select x r, a ∈ inventory x := by
  cases r with
  | variety h d => cases x <;> cases h <;> cases d <;> decide
  | result hs c m =>
    simp only [select, partialResult, takeKan]
    by_cases hp : x ∈ participles
    · simp only [if_pos hp]
      split
      · simp [participles] at hp
        rcases hp with rfl | rfl | rfl <;> decide
      · simp
    · simp [hp]
  | denotation d => cases x <;> cases d <;> decide
  | unqualified | completionOfStudy => cases x <;> decide
  | simpleComparison b => cases x <;> cases b <;> decide
  | hue h =>
    by_cases hx : x = .lohita ∨ x = .kala
    · obtain ⟨g,b,n,l,d⟩ := h
      rcases hx with rfl | rfl <;> cases g <;> cases b <;> cases n <;>
        cases l <;> cases d <;> decide
    · simp [select, colour, hx]
  | representation l =>
    intro a ha
    obtain ⟨hx, _, _, he⟩ := (image_iff x l a).mp ha
    simp [imageBases] at hx
    rcases he with ⟨_, rfl⟩ | ⟨hn, rfl⟩
    · rcases hx with rfl | rfl | rfl <;> decide
    · rcases hx with rfl | rfl | rfl
      · decide
      · decide
      · exact (hn (.inl rfl)).elim

def witnesses : List Request :=
  [.unqualified, .variety .sup .other, .variety .sup .sesame, .variety .sup .rice,
   .result [.kta] false none, .denotation .covering, .completionOfStudy,
   .hue ⟨false, false, true, false, false⟩, .simpleComparison true,
   .representation {similar := true, replica := true},
   .representation {similar := true, naming := true, human := true}]

theorem witnessed (x : Base) : ∀ a ∈ inventory x, ∃ r ∈ witnesses, a ∈ select x r := by
  cases x <;> decide

theorem inventory_iff (x : Base) (a : Affix) :
    a ∈ inventory x ↔ ∃ r, a ∈ select x r := by
  constructor
  · intro h
    obtain ⟨r, _, hr⟩ := witnessed x a h
    exact ⟨r, hr⟩
  · rintro ⟨r, hr⟩
    exact sound x r a hr

def vocabulary : List Base :=
  [.sthula, .anu, .masa, .isu, .krsna, .yava, .patu, .mrdu, .brhati, .avi,
   .longYava, .snata, .bhinna, .krta, .lohita, .kala, .karka, .asva, .devapatha]

abbrev Parse := Base × Affix

def dictionary : List Parse :=
  vocabulary.flatMap fun x => (inventory x).map (x, ·)

def analyze (s : String) : List Parse :=
  dictionary.filter fun (x, a) => (spell x a).contains s

theorem analyze_iff (s : String) (x : Base) (a : Affix) :
    (x, a) ∈ analyze s ↔ ∃ r, a ∈ select x r ∧ s ∈ spell x a := by
  have hv : x ∈ vocabulary := by cases x <;> decide
  simp [analyze, dictionary, hv, inventory_iff, exists_and_right]

theorem generate_iff (x : Base) (r : Request) (s : String) :
    s ∈ forms x r ↔ ∃ a ∈ select x r, (x, a) ∈ analyze s := by
  rw [forms, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hs⟩
    exact ⟨a, ha, (analyze_iff ..).mpr ⟨r, ha, hs⟩⟩
  · rintro ⟨a, ha, h⟩
    obtain ⟨_, _, hs⟩ := (analyze_iff ..).mp h
    exact ⟨a, ha, hs⟩

theorem lookup_generated (x : Base) :
    ∀ a ∈ inventory x, ∀ s ∈ spell x a,
      analyze s = if s = "avika" then [(.avi, .ka), (.avi, .kan)] else [(x, a)] := by
  cases x <;> decide

end Panini.Derivation.SecondarySuffix
