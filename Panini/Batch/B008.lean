import Std

/-!
# Coordination, indicatory sounds and grammatical scope

Restricted models for 1.2.66–73 and 1.3.1–12. The text follows
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt .
The numbered references below are to S. C. Vasu's commentary at
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.2.66/ through
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.2.73/ and
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.3.1/ through
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.3.12/ .

The first operation, ordered assignment, also supplies the lexical pairs
for 1.2.68. In the second part a single pass over taught forms records
the markers that license a later operation even after their elision.
-/

namespace Panini.Batch.B008

/-! ## Equal lists and ekaśeṣa -/

variable {α β : Type}

/-- 1.3.10. Failure leaves unequal lists for other interpretive rules.
The caller supplies two enumerations standing in the required relation. -/
def assign (xs : List α) (ys : List β) : Option (List (α × β)) :=
  if xs.length = ys.length then some (xs.zip ys) else none

-- coverage: 1.3.10 | ordered_assignment | Two corresponding enumerations of equal length recover both lists and match at every index.
theorem ordered_assignment {xs : List α} {ys : List β} {ps : List (α × β)}
    (h : assign xs ys = some ps) :
    ps.map Prod.fst = xs ∧ ps.map Prod.snd = ys ∧
      ∀ (i : Nat) (x : α) (y : β), ps[i]? = some (x,y) ↔
        xs[i]? = some x ∧ ys[i]? = some y := by
  unfold assign at h
  split at h
  · rename_i eq
    cases h
    exact ⟨List.map_fst_zip (Nat.le_of_eq eq), List.map_snd_zip (Nat.le_of_eq eq.symm),
      fun _ _ _ => List.getElem?_zip_eq_some⟩
  · contradiction

theorem unequal_rejected (xs : List α) (ys : List β) :
    assign xs ys = none ↔ xs.length ≠ ys.length := by
  simp [assign]

/-!
Input to the following operation consists of two coordinated expressions
in a common case. They may jointly denote a pair, a plurality, or a herd
of at least three. A shared base requires identity of meaning as well as
of lemma, apart from gender. For example a wife reading and an occupation
reading receive distinct sense keys. Animal features apply to the whole
class in question. A herd is distinguished from two individuals.

Only admissible lexical analyses are intended. The output records the
retained stem and agreement number before inflection, or the alternative
of keeping both stems. An empty result means no choice by these rules.
For 1.2.69 we follow the Kāśikā and Bālamanoramā at
https://avg-sanskrit.org/sutras/1-2-69.html in attaching the option to
singular treatment. Cf. the Kāśikā on optional retention in 1.2.70–71
at https://sanskritvidya.com/panini/1/2/70 and
https://sanskritvidya.com/panini/1/2/71 .
-/

inductive Gender where
  | masc | fem | neut
  deriving DecidableEq, Repr

inductive Count where
  | sg | du | pl
  deriving DecidableEq, Repr

inductive Collection where
  | pair | plurality | herd
  deriving DecidableEq, Repr

def Collection.count : Collection → Count
  | .pair => .du
  | .plurality | .herd => .pl

structure Animal where
  domestic : Bool
  cloven : Bool
  young : Bool
  deriving DecidableEq, Repr

structure Base where
  lemma : String
  sense : Nat := 0
  animal : Option Animal := none
  deriving DecidableEq, Repr

inductive Kin where
  | brother | sister | son | daughter | father | mother | fatherInLaw | motherInLaw
  deriving DecidableEq, Repr

/-- Gotra and yuvan derivatives have already been analysed. The older
woman is in the family position described by Vasu's note to 1.2.66.
The junior represents the masculine yuvan derivative. -/
inductive Lineage where
  | olderWoman | olderMan | junior
  deriving DecidableEq, Repr

/-- A small sample of tyadādi, used here only in the masculine. -/
inductive Pronoun where
  | tad | yad | kim
  deriving DecidableEq, Repr

inductive Stem where
  | common (base : Base) (gender : Gender)
  | kin (relation : Kin)
  | lineage (family : String) (role : Lineage)
  | pron (p : Pronoun)
  deriving DecidableEq, Repr

inductive Reading where
  | one (stem : Stem) (number : Count)
  | both (number : Count)
  deriving DecidableEq, Repr

/-- The two lists of 1.2.68 are paired by 1.3.10. The optional rules
1.2.70–71 retain the ordinary dual even when a single stem survives. -/
def relatives (x y : Kin) : List Reading :=
  let pairs := (assign [Kin.brother, .son] [Kin.sister, .daughter]).getD []
  if (x,y) ∈ pairs then [.one (.kin x) .du]
  else if (y,x) ∈ pairs then [.one (.kin y) .du]
  else match x, y with
    | .father, .mother | .mother, .father =>
      [.one (.kin .father) .du, .both .du]
    | .fatherInLaw, .motherInLaw | .motherInLaw, .fatherInLaw =>
      [.one (.kin .fatherInLaw) .du, .both .du]
    | _, _ => []

/-- 1.2.73 with the divided-hoof qualification of the vārttika. -/
def mixedGender (c : Collection) (b : Base) : Gender :=
  match c, b.animal with
  | .herd, some a =>
    if a.domestic && a.cloven && !a.young then .fem else .masc
  | _, _ => .masc

def byGender (c : Collection) (b : Base) : Gender → Gender → List Reading
  | .masc, .fem | .fem, .masc => [.one (.common b (mixedGender c b)) c.count]
  | .neut, .masc | .neut, .fem | .masc, .neut | .fem, .neut =>
    [.one (.common b .neut) c.count, .one (.common b .neut) .sg]
  | _, _ => []

def coordinate (c : Collection) : Stem → Stem → List Reading
  | .lineage f .olderWoman, .lineage g .junior
  | .lineage g .junior, .lineage f .olderWoman =>
    if c = .pair ∧ f = g then [.one (.lineage f .olderMan) .du] else []
  | .common b x, .common d y => if b = d then byGender c b x y else []
  | .kin x, .kin y => if c = .pair then relatives x y else []
  | .pron p, .common _ .masc | .common _ .masc, .pron p =>
    if c = .pair then [.one (.pron p) .du] else []
  | _, _ => []

-- coverage: 1.2.66 | gotra_feminine | A female elder and junior give the corresponding masculine elder dual exactly for a common lineage.
theorem gotra_feminine (f g : String) :
    .one (.lineage f .olderMan) .du ∈
      coordinate .pair (.lineage f .olderWoman) (.lineage g .junior) ↔ f = g := by
  by_cases e : f = g <;> simp [coordinate, e]

-- coverage: 1.2.67 | masculine_pair | In a masculine and feminine pair the masculine dual survives exactly when base and sense agree.
theorem masculine_pair (b d : Base) :
    .one (.common b .masc) .du ∈
      coordinate .pair (.common b .masc) (.common d .fem) ↔ b = d := by
  by_cases e : b = d <;> simp [coordinate, e, byGender, mixedGender, Collection.count]

theorem spouse_reading_excluded (s : String) :
    coordinate .pair (.common ⟨s, 0, none⟩ .masc) (.common ⟨s, 1, none⟩ .fem) = [] := by
  simp [coordinate]

-- coverage: 1.2.68 | mandatory_kin | Exactly the aligned sibling and child pairs in either order yield only a single dual stem.
theorem mandatory_kin (x y : Kin) :
    (∃ k, coordinate .pair (.kin x) (.kin y) = [.one (.kin k) .du]) ↔
      (x = .brother ∧ y = .sister) ∨ (x = .sister ∧ y = .brother) ∨
      (x = .son ∧ y = .daughter) ∨ (x = .daughter ∧ y = .son) := by
  cases x <;> cases y <;> simp [coordinate, relatives, assign]

theorem aligned_heads :
    coordinate .pair (.kin .sister) (.kin .brother) = [.one (.kin .brother) .du] ∧
    coordinate .pair (.kin .son) (.kin .daughter) = [.one (.kin .son) .du] ∧
    coordinate .pair (.kin .brother) (.kin .daughter) = [] ∧
    coordinate .pair (.kin .son) (.kin .sister) = [] := by decide

-- coverage: 1.2.69 | neuter_choices | Mixed neuter agreement for one base permits ordinary number or singular treatment only.
theorem neuter_choices (b : Base) (g : Gender) (c : Collection) (h : g ≠ .neut) :
    coordinate c (.common b .neut) (.common b g) =
      [.one (.common b .neut) c.count, .one (.common b .neut) .sg] ∧
    .both c.count ∉ coordinate c (.common b g) (.common b .neut) := by
  cases g <;> simp_all [coordinate, byGender]

-- coverage: 1.2.70 | parents | Either order permits the father dual or retention of both stems in the dual.
theorem parents (r : Reading) :
    (r ∈ coordinate .pair (.kin .father) (.kin .mother) ↔
      r = .one (.kin .father) .du ∨ r = .both .du) ∧
    coordinate .pair (.kin .mother) (.kin .father) =
      coordinate .pair (.kin .father) (.kin .mother) := by
  simp [coordinate, relatives, assign]

-- coverage: 1.2.71 | parents_in_law | Either order permits the father-in-law dual or retention of both stems in the dual.
theorem parents_in_law (r : Reading) :
    (r ∈ coordinate .pair (.kin .motherInLaw) (.kin .fatherInLaw) ↔
      r = .one (.kin .fatherInLaw) .du ∨ r = .both .du) ∧
    coordinate .pair (.kin .motherInLaw) (.kin .fatherInLaw) =
      coordinate .pair (.kin .fatherInLaw) (.kin .motherInLaw) := by
  simp [coordinate, relatives, assign]

-- coverage: 1.2.72 | pronoun_obligatory | A masculine tad, yad or kim with one masculine non-pronominal base forces the pronoun dual.
theorem pronoun_obligatory (b : Base) (p : Pronoun) (r : Reading) :
    (r ∈ coordinate .pair (.pron p) (.common b .masc) ↔ r = .one (.pron p) .du) ∧
    .both .du ∉ coordinate .pair (.common b .masc) (.pron p) := by
  simp [coordinate]

-- coverage: 1.2.73 | herd_exception | Feminine retention for mixed animal groups requires a herd of mature domestic cloven-hoofed animals.
theorem herd_exception (s : String) (k : Nat) (a : Animal) (c : Collection) :
    let b : Base := ⟨s, k, some a⟩
    .one (.common b .fem) .pl ∈ coordinate c (.common b .fem) (.common b .masc) ↔
      c = .herd ∧ a.domestic = true ∧ a.cloven = true ∧ a.young = false := by
  cases c <;> simp [coordinate, byGender, mixedGender, Collection.count, and_assoc]
  split <;> simp_all

/-- Reversing the order of mention does not affect agreement or the
choice of the survivor. This says nothing about compound word order. -/
theorem coordinate_comm (c : Collection) (x y : Stem) :
    coordinate c x y = coordinate c y x := by
  cases x <;> cases y
  case common.common a g b h =>
    by_cases e : a = b
    · subst b
      cases g <;> cases h <;> rfl
    · simp [coordinate, e, Ne.symm e]
  case kin.kin a b =>
    have eq : relatives a b = relatives b a := by cases a <;> cases b <;> decide
    simp only [coordinate, eq]
  case common.kin _ g _ => cases g <;> rfl
  case common.lineage _ g _ h => cases g <;> cases h <;> rfl
  case common.pron _ g _ => cases g <;> rfl
  case kin.common _ _ g => cases g <;> rfl
  case kin.lineage _ _ h => cases h <;> rfl
  case lineage.common _ h _ g => cases h <;> cases g <;> rfl
  case lineage.kin _ h _ => cases h <;> rfl
  case lineage.lineage _ g _ h => cases g <;> cases h <;> rfl
  case lineage.pron _ h _ => cases h <;> rfl
  case pron.common _ _ g => cases g <;> rfl
  case pron.lineage _ _ h => cases h <;> rfl
  all_goals rfl

/-!
## Recognition and elision of it (1.3.2–9)

Inputs are segmented and carry lexical nasality and any relevant accent.
To distinguish teaching forms from prose, the caller supplies a domain.
Secondary derivation and inflection are independent properties of an affix.
The model implements the regular rules only. Excluded are special instances
of at, initial replacements such as jh → ant, lexical exceptions such as
cuñcup and caṇap, and further conventions for groups such as yu and vu.
This is a single pass on the original positions. Deleting a final vowel
never exposes a *new* final consonant to 1.3.3.
-/

inductive Place where
  | velar | palatal | retroflex | dental | labial
  deriving DecidableEq, Repr

inductive Manner where
  | voiceless | voicelessAsp | voiced | voicedAsp | nasal
  deriving DecidableEq, Repr

inductive Consonant where
  | stop (place : Place) (manner : Manner)
  | y | v | r | l | sh | ss | s | h
  deriving DecidableEq, Repr

inductive Vowel where
  | a | aa | i | ii | u | uu | vocalicR | longR | vocalicL | e | ai | o | au
  deriving DecidableEq, Repr

inductive Accent where
  | unspecified | udatta | anudatta | svarita
  deriving DecidableEq, Repr

inductive Phone where
  | c (consonant : Consonant)
  | v (vowel : Vowel) (tone : Accent) (nasal : Bool)
  deriving DecidableEq, Repr

def oral (v : Vowel) : Phone := .v v .unspecified false

inductive Domain where
  | prose
  | root
  | otherInstruction
  | affix (taddhita vibhakti : Bool)
  deriving DecidableEq, Repr

def Domain.inflection : Domain → Bool
  | .affix _ v => v
  | _ => false

/-- A two-sound initial is represented by a single marker. -/
inductive Piece where
  | kept (p : Phone)
  | marker (p : Phone)
  | opening (c : Consonant) (v : Vowel)
  deriving DecidableEq, Repr

def Piece.original : Piece → List Phone
  | .kept p | .marker p => [p]
  | .opening c v => [.c c, oral v]

def Piece.overt : Piece → List Phone
  | .kept p => [p]
  | _ => []

def Piece.lost : Piece → List Phone
  | .kept _ => []
  | p => p.original

def slot (p : Phone) (b : Bool) : Piece := if b then .marker p else .kept p

def tusma : Consonant → Bool
  | .stop .dental _ | .s | .stop .labial .nasal => true
  | _ => false

def mark (d : Domain) (last : Bool) (p : Phone) : Bool :=
  if d = .prose then false
  else match p with
  | .v _ _ nasal => nasal
  | .c c => last && !(d.inflection && tusma c)

/-- Scans the positions remaining after the initial rule, if any. -/
def scan (d : Domain) : List Phone → List Piece
  | [] => []
  | p :: ps => slot p (mark d ps.isEmpty p) :: scan d ps

def interior (d : Domain) (p : Phone) : Piece := slot p (mark d false p)

theorem split_scan (d : Domain) (before after : List Phone) (p : Phone) :
    scan d (before ++ p :: after) =
      before.map (interior d) ++ scan d (p :: after) := by
  induction before with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.map_cons]
    rw [scan, ih]
    cases xs <;> rfl

-- coverage: 1.3.2 | nasal_vowel | At any remaining position of a taught form a nasal vowel becomes a marker irrespective of accent.
theorem nasal_vowel (d : Domain) (h : d ≠ .prose) (xs ys : List Phone)
    (v : Vowel) (a : Accent) :
    scan d (xs ++ .v v a true :: ys) =
      xs.map (interior d) ++ .marker (.v v a true) :: scan d ys := by
  rw [split_scan, scan]
  simp [mark, slot, h]

-- coverage: 1.3.3 | final_consonant | Any terminal consonant in a taught non-inflectional remainder is indicatory.
theorem final_consonant (d : Domain) (h : d ≠ .prose) (hn : d.inflection = false)
    (xs : List Phone) (c : Consonant) :
    scan d (xs ++ [.c c]) = xs.map (interior d) ++ [.marker (.c c)] := by
  rw [split_scan]
  simp [scan, slot, mark, h, hn]

-- coverage: 1.3.4 | vibhakti_finals | In regular inflection exactly the dental series, s and m survive in final position of the remainder.
theorem vibhakti_finals (t : Bool) (c : Consonant) :
    scan (.affix t true) [.c c] = [.kept (.c c)] ↔
    c ∈ [.stop .dental .voiceless, .stop .dental .voicelessAsp,
      .stop .dental .voiced, .stop .dental .voicedAsp, .stop .dental .nasal,
      .s, .stop .labial .nasal] := by
  change [slot (.c c) (!tusma c)] = [.kept (.c c)] ↔ _
  cases c with
  | stop p m => cases p <;> cases m <;> decide
  | _ => decide

def openingPair : Consonant → Vowel → Bool
  | .stop .palatal .nasal, .i
  | .stop .retroflex .voiceless, .u
  | .stop .retroflex .voiced, .u => true
  | _, _ => false

def affixInitial (taddhita : Bool) : Consonant → Bool
  | .ss | .stop .palatal _ | .stop .retroflex _ => true
  | .l | .sh | .stop .velar _ => !taddhita
  | _ => false

def analyse : Domain → List Phone → List Piece
  | .root, .c c :: .v v .unspecified false :: ps =>
    if openingPair c v then .opening c v :: scan .root ps
    else scan .root (.c c :: oral v :: ps)
  | .affix t f, .c c :: ps =>
    if affixInitial t c then .marker (.c c) :: scan (.affix t f) ps
    else scan (.affix t f) (.c c :: ps)
  | d, ps => scan d ps

def surface (d : Domain) (ps : List Phone) : List Phone :=
  (analyse d ps).flatMap Piece.overt

-- coverage: 1.3.5 | root_openings | Initial ñi, ṭu and ḍu are single two-phone markers in roots, leaving the same remainder.
theorem root_openings (ps : List Phone) :
    let rest := scan .root ps
    analyse .root (.c (.stop .palatal .nasal) :: oral .i :: ps) =
      .opening (.stop .palatal .nasal) .i :: rest ∧
    analyse .root (.c (.stop .retroflex .voiceless) :: oral .u :: ps) =
      .opening (.stop .retroflex .voiceless) .u :: rest ∧
    analyse .root (.c (.stop .retroflex .voiced) :: oral .u :: ps) =
      .opening (.stop .retroflex .voiced) .u :: rest := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 1.3.6 | initial_ss | Initial ṣ disappears in affixes and is preserved in a non-affix context before a vowel.
theorem initial_ss (t f : Bool) (ps : List Phone) :
    surface (.affix t f) (.c .ss :: ps) = (scan (.affix t f) ps).flatMap Piece.overt ∧
    surface .otherInstruction (.c .ss :: oral .a :: ps) =
      .c .ss :: surface .otherInstruction (oral .a :: ps) := by
  exact ⟨rfl, rfl⟩

-- coverage: 1.3.7 | cutu_initials | Regular affix-initial palatal and retroflex stops of every series are markers.
theorem cutu_initials (t f : Bool) (m : Manner) (ps : List Phone) :
    let d := Domain.affix t f
    analyse d (.c (.stop .palatal m) :: ps) =
      .marker (.c (.stop .palatal m)) :: scan d ps ∧
    analyse d (.c (.stop .retroflex m) :: ps) =
      .marker (.c (.stop .retroflex m)) :: scan d ps := by
  exact ⟨rfl, rfl⟩

private theorem scan_secondary (f : Bool) (ps : List Phone) :
    scan (.affix true f) ps = scan (.affix false f) ps := by
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    rw [scan, scan, ih]
    rfl

-- coverage: 1.3.8 | lasaku_contrast | Taddhita preserves initial l, ś or a velar before a vowel while a regular non-taddhita affix loses it.
theorem lasaku_contrast (c : Consonant) (hc : c = .l ∨ c = .sh ∨ ∃ m, c = .stop .velar m)
    (f : Bool) (v : Vowel) (ps : List Phone) :
    surface (.affix true f) (.c c :: oral v :: ps) =
      .c c :: surface (.affix false f) (.c c :: oral v :: ps) := by
  have pair : affixInitial true c = false ∧ affixInitial false c = true := by
    rcases hc with rfl | rfl | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩
  simp only [surface, analyse, pair.1, pair.2, Bool.false_eq_true, if_false, if_true,
    scan_secondary]
  rfl

private theorem slot_original (p : Phone) (b : Bool) : (slot p b).original = [p] := by
  cases b <;> rfl

private theorem scan_original (d : Domain) (ps : List Phone) :
    (scan d ps).flatMap Piece.original = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [scan, slot_original, ih]

theorem reconstruction (d : Domain) (ps : List Phone) :
    (analyse d ps).flatMap Piece.original = ps := by
  unfold analyse
  split
  · split <;> simp [scan_original, Piece.original, oral]
  · split <;> simp [scan_original, Piece.original]
  · exact scan_original _ _

private theorem partition_pieces (pieces : List Piece) :
    (pieces.flatMap Piece.overt).Sublist (pieces.flatMap Piece.original) ∧
    (pieces.flatMap Piece.overt).length + (pieces.flatMap Piece.lost).length =
      (pieces.flatMap Piece.original).length := by
  induction pieces with
  | nil => exact ⟨.slnil, rfl⟩
  | cons p ps ih =>
    constructor
    · cases p with
      | kept x => exact .cons₂ _ ih.1
      | marker x => exact .cons _ ih.1
      | opening c v => exact .cons _ (.cons _ ih.1)
    · have h := ih.2
      cases p <;> simp only [List.flatMap_cons, List.length_append, Piece.overt,
        Piece.lost, Piece.original, List.length_cons, List.length_nil] <;> omega

-- coverage: 1.3.9 | elision | Survivors are an ordered subsequence and the deficit equals the full phone count of all recorded markers.
theorem elision (d : Domain) (ps : List Phone) :
    (surface d ps).Sublist ps ∧
    (surface d ps).length + ((analyse d ps).flatMap Piece.lost).length = ps.length := by
  have h := partition_pieces (analyse d ps)
  rw [reconstruction] at h
  exact h

theorem prose_preserved (ps : List Phone) : surface .prose ps = ps := by
  change (scan .prose ps).flatMap Piece.overt = ps
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [scan, mark, slot, Piece.overt, ih]

/-- jas loses initial j but retains final s. śap loses both its consonants.
In ḍukṛñ the removal of ḍu leaves k in place. -/
theorem worked_elisions :
    surface (.affix false true) [.c (.stop .palatal .voiced), oral .a, .c .s] =
      [oral .a, .c .s] ∧
    surface (.affix false false) [.c .sh, oral .a, .c (.stop .labial .voiceless)] =
      [oral .a] ∧
    surface .root [.c (.stop .retroflex .voiced), oral .u,
      .c (.stop .velar .voiceless), oral .vocalicR, .c (.stop .palatal .nasal)] =
      [.c (.stop .velar .voiceless), oral .vocalicR] := by
  decide

/-!
## Root recognition and the choice of endings

For 1.3.1, 11 and 12 see also the Kāśikā entries
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.3.1.htm ,
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.3.11.htm and
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.3.12.htm .
The sample consists of bhū, edh, śī and kṛ, retaining only accents
pertinent to 1.3.12. Matching is on the form immediately after it-lopa.
The use is supplied semantically. No derivation of a finite verb or
default selection of a different ending is inferred from failure.
-/

def bhu : List Phone := [.c (.stop .labial .voicedAsp), oral .uu]
def edha : List Phone := [oral .e, .c (.stop .dental .voicedAsp), .v .a .anudatta true]
def shiNg : List Phone := [.c .sh, oral .ii, .c (.stop .velar .nasal)]
def dukrn : List Phone := [.c (.stop .retroflex .voiced), oral .u,
  .c (.stop .velar .voiceless), oral .vocalicR, .c (.stop .palatal .nasal)]

def rootList := [bhu, edha, shiNg, dukrn]

inductive Use where
  | action | nominal
  deriving DecidableEq, Repr

/-- Retain the original teaching form for the next operation. -/
def roots (u : Use) (form : List Phone) : List (List Phone) :=
  if u = .action then rootList.filter fun e => decide (surface .root e = form)
  else []

-- coverage: 1.3.1 | root_recognition | Action readings of four taught roots are recognized by their forms after marker deletion.
theorem root_recognition (u : Use) (form e : List Phone) :
    e ∈ roots u form ↔ u = .action ∧
      (e = bhu ∨ e = edha ∨ e = shiNg ∨ e = dukrn) ∧ surface .root e = form := by
  cases u <;> simp [roots, rootList]

theorem root_counterexamples :
    roots .action bhu = [bhu] ∧ roots .nominal bhu = [] ∧
    roots .action [.c (.stop .velar .voiceless), oral .vocalicR] = [dukrn] ∧
    roots .action edha = [] := by decide

/-- Even an anudātta vowel has to be an it to trigger this rule. -/
def middleSignal : Piece → Bool
  | .marker (.v _ .anudatta _) | .marker (.c (.stop .velar .nasal)) => true
  | _ => false

theorem signal_iff (p : Piece) :
    middleSignal p = true ↔ p = .marker (.c (.stop .velar .nasal)) ∨
      ∃ v n, p = .marker (.v v .anudatta n) := by
  cases p with
  | kept | opening => simp [middleSignal]
  | marker p =>
    cases p with
    | v v a n => cases a <;> simp [middleSignal]
    | c c =>
      cases c with
      | stop pl m => cases pl <;> cases m <;> simp [middleSignal]
      | _ => simp [middleSignal]

/-- The marker condition can be tested on any list of analyses,
independently of our small sample of roots. -/
theorem recorded_signal (ps : List Piece) :
    ps.any middleSignal = true ↔
      .marker (.c (.stop .velar .nasal)) ∈ ps ∨
      ∃ v n, .marker (.v v .anudatta n) ∈ ps := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, hp, hs⟩
    rcases (signal_iff p).mp hs with rfl | ⟨v, n, rfl⟩
    · exact .inl hp
    · exact .inr ⟨v, n, hp⟩
  · rintro (h | ⟨v, n, h⟩)
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, rfl⟩

def atmanepada (u : Use) (form : List Phone) : List (List Phone) :=
  (roots u form).filter fun e => (analyse .root e).any middleSignal

-- coverage: 1.3.12 | middle_endings | Among the four roots exactly edh and śī license middle endings here via an elided low vowel or ṅ.
theorem middle_endings (u : Use) (form e : List Phone) :
    e ∈ atmanepada u form ↔ u = .action ∧
      ((e = edha ∧ form = [oral .e, .c (.stop .dental .voicedAsp)]) ∨
       (e = shiNg ∧ form = [.c .sh, oral .ii])) := by
  rw [atmanepada, List.mem_filter, root_recognition]
  constructor
  · rintro ⟨⟨hu, he, hform⟩, h⟩
    refine ⟨hu, ?_⟩
    rcases he with rfl | rfl | rfl | rfl
    · exact (Bool.false_ne_true h).elim
    · exact .inl ⟨rfl, hform.symm⟩
    · exact .inr ⟨rfl, hform.symm⟩
    · exact (Bool.false_ne_true h).elim
  · rintro ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> decide

theorem unmarked_low_vowel :
    (analyse .root [.v .a .anudatta false]).any middleSignal = false ∧
    (analyse .root [.v .a .anudatta true]).any middleSignal = true ∧
    (analyse .root [.v .a .svarita true]).any middleSignal = false := by decide

/-! ## Svarita and forward scope

We implement the forward reading of 1.3.11. The marked words and
inclusive end points of the scopes are editorial input. The indices
below are linear positions in one series. Ending a topic by accent alone
and reconstructing lost accents are outside this operation.
-/

structure Heading (α : Type) where
  term : α
  tone : Accent
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

def inherited (n : Nat) (heads : List (Heading α)) : List α :=
  (heads.filter fun h =>
    decide (h.tone = .svarita ∧ h.start < n ∧ n ≤ h.stop)).map Heading.term

-- coverage: 1.3.11 | inherited_iff | In forward scopes a heading contributes exactly at later positions within its supplied extent if marked svarita.
theorem inherited_iff (n : Nat) (heads : List (Heading α)) (term : α) :
    term ∈ inherited n heads ↔
      ∃ h ∈ heads, h.term = term ∧ h.tone = .svarita ∧ h.start < n ∧ n ≤ h.stop := by
  simp only [inherited, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨h, ⟨hm, hs⟩, ht⟩
    exact ⟨h, hm, ht, hs⟩
  · rintro ⟨h, hm, ht, hs⟩
    exact ⟨h, ⟨hm, hs⟩, ht⟩

/-- The 1.3.12 heading through 1.3.77, following Vasu on 1.3.12. -/
theorem middle_scope :
    let h : Heading String := ⟨"ātmanepadam", .svarita, 12, 77⟩
    inherited 12 [h] = [] ∧ inherited 13 [h] = ["ātmanepadam"] ∧
    inherited 77 [h] = ["ātmanepadam"] ∧ inherited 78 [h] = [] ∧
    inherited 13 [{ h with tone := .udatta }] = [] := by decide

end Panini.Batch.B008

