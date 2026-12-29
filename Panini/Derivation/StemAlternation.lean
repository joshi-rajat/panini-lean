import Panini.Batch.B004
import Panini.Batch.B013
import Panini.Batch.B157
import Panini.Batch.B164
import Panini.Batch.B185
import Panini.Batch.B199
import Panini.Grammar.Paradigm

/-!
# Six masculine n-stems across the 21 non-address slots

Ordinary unaccented, uncompounded rājan, śvan, yuvan, ātman,
pathin and mathin. The input is an already identified prātipadika
with a nonvocative case and number. We keep the original suP citation
throughout. The local affix table supplies its conventional spoken
segments after marker removal. Stem processing uses one SLP1 character
per sound. The final output is IAST at pause.

The seven cases and three numbers distinguish three contexts.
A strong suffix excludes bha even when its first sound is a vowel.
Otherwise a vowel-initial suffix gives bha and a consonant-initial
suffix gives pada. The same tests feed both lexical families.

* Kāśikā on śvan, yuvan, optional loss before ṅi and cluster protection
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.133.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.136.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.137.htm
* Kāśikā on strong and weak pathin and mathin
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.87.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.88.htm
* Further paradigm checks
  https://docs.filologi.no/sanskrit/Bucknell_Sanskrit_Manual.pdf#page=55
  https://vishvasa.github.io/sanskrit/vyAkaraNam/whitney/09_Chapter_V_NOUNS_AND_ADJECTIVES/
-/

namespace Panini.Derivation.StemAlternation

open Batch Grammar
open Batch.B063 (Case Count)

def slot (c : Case) (n : Count) : B164.Slot :=
  let v := match c with
    | .nom => B164.Vibhakti.nom | .acc => .acc | .instr => .ins
    | .dat => .dat | .abl => .abl | .gen => .gen | .loc => .loc
  ⟨v, match n with | .sg => .sg | .du => .du | .pl => .pl⟩

def body : String → List Char
  | "su" => ['s']
  | "au" | "auṭ" => ['O']
  | "jas" | "śas" | "ṅasi" | "ṅas" => ['a','s']
  | "am" => ['a','m']
  | "ṭā" => ['A']
  | "bhyām" => ['B','y','A','m']
  | "bhis" => ['B','i','s']
  | "bhyas" => ['B','y','a','s']
  | "ṅe" => ['e']
  | "os" => ['o','s']
  | "ām" => ['A','m']
  | "ṅi" => ['i']
  | "sup" => ['s','u']
  | _ => []

def strongEnding : Case → Count → Option B151.Ending
  | .nom, .sg => some .su | .nom, .du => some .au | .nom, .pl => some .jas
  | .acc, .sg => some .am | .acc, .du => some .auT
  | _, _ => none

def initial (ch : Char) : Option Sound :=
  match ch with
  | 'a' | 'A' => some .a | 'i' => some .i | 'O' => some .au
  | 'B' => some .bh | 'o' => some .o | 'e' => some .e | 's' => some .s
  | _ => none

def status (c : Case) (n : Count) : Option B013.Status := do
  if (strongEnding c n).isSome then none else
    let first ← (body (B063.sup c n)).head?
    let phone ← initial first
    return B013.svadiStatus "" ⟨phone, none, false⟩

-- coverage: 4.1.2 | slot_agreement | Preserve all 21 original suP citations while translating spoken onsets, including aspirated bh as one phone.
-- coverage: 1.1.43 | slot_agreement | The five nonneuter strong slots have their own B151 endings.
-- coverage: 1.4.17 | slot_agreement | Weak consonant-initial suffixes confer pada on the stem.
-- coverage: 1.4.18 | slot_agreement | Weak vowel-initial suffixes confer bha. Strong vowels are excluded.
-- connects: Panini.Batch.B063 | Panini.Batch.B164 | slot_agreement | After stripping the citation the onset, su identity and strong flag agree in every slot.
-- connects: Panini.Batch.B013 | Panini.Batch.B164 | slot_agreement | The table-based vowel test for bha agrees with the lexical alternation module throughout.
-- connects: Panini.Batch.B151 | Panini.Batch.B164 | slot_agreement | The strong case interface for lengthening and the exceptional in-stem filter pick the same slots.
theorem slot_agreement (c : Case) (n : Count) :
    (body (B063.sup c n)).head? = some (slot c n).onset ∧
    ((slot c n).su = true ↔ B063.sup c n = "su") ∧
    (strongEnding c n).any B151.strong = (slot c n).strong ∧
    (status c n = none ↔ (slot c n).strong = true) ∧
    (status c n = some .bha ↔ (slot c n).bha = true) ∧
    (status c n = some .pada ↔ (slot c n).strong = false ∧ (slot c n).bha = false) := by
  cases c <;> cases n <;> decide

/-- A quotient of the B157 an-stem operation on nonneuter case
suffixes. Ṭā supplies the ordinary bha operation and ṅi the optional
operation. The caller retains the actual ending for later attachment.
The two derivational and neuter contexts excluded below are outside
this interface. -/
def anWindow (front : String) (bha locative : Bool) : List String :=
  if bha then B157.anForms (if locative then .ni else .ta) front
  else [front ++ "an"]

-- coverage: 6.4.129 | factor_bha | The nonneuter an-stem edit factors through bha and locative ṅi, with identity in the non-bha branch.
theorem factor_bha (front : String) (e : B157.Suffix)
    (hd : e ≠ .anDeriv) (hn : e ≠ .shiDual) :
    B157.bhaStage e (.an front) = anWindow front e.bha (decide (e = .ni)) := by
  cases e <;> first | rfl | contradiction

/-- The exact overlap with B157's smaller case inventory. -/
def common : B157.Suffix → Option (Case × Count)
  | .suNom => some (.nom, .sg) | .au => some (.nom, .du)
  | .sas => some (.acc, .pl) | .ta => some (.instr, .sg)
  | .ni => some (.loc, .sg) | .bhyam => some (.instr, .du)
  | .suLoc => some (.loc, .pl)
  | _ => none

def anBases (front : String) (c : Case) (n : Count) :=
  anWindow front (slot c n).bha (decide (B063.sup c n = "ṅi"))

-- connects: Panini.Batch.B157 | Panini.Batch.B164 | shared_suffixes | On the shared case slots preserve every operation-relevant distinction and the actual onset.
theorem shared_suffixes (front : String) (e : B157.Suffix) (c : Case) (n : Count)
    (h : common e = some (c, n)) :
    e.initial = (slot c n).onset ∧ e.strong = (slot c n).strong ∧
    e.bha = (slot c n).bha ∧ B157.bhaStage e (.an front) = anBases front c n := by
  cases e <;> simp [common] at h <;> rcases h with ⟨rfl, rfl⟩ <;> exact ⟨rfl,rfl,rfl,rfl⟩

inductive An where
  | king | dog | youth | self
  deriving Repr, DecidableEq

def An.front : An → String
  | .king => "rAj" | .dog => "Sv" | .youth => "yuv" | .self => "Atm"

inductive In where
  | road | churn
  deriving Repr, DecidableEq

def In.raw : In → List Char
  | .road => B164.pathin | .churn => B164.mathin

def In.first : In → Char
  | .road => 'p' | .churn => 'm'

inductive Lexeme where
  | anStem (root : An)
  | inStem (root : In)
  deriving Repr, DecidableEq

def Lexeme.raw : Lexeme → String
  | .anStem r => r.front ++ "an"
  | .inStem r => String.mk r.raw

def bases (c : Case) (n : Count) : Lexeme → List String
  | .anStem r => anBases r.front c n
  | .inStem r => [String.mk (B164.inStem r.raw (slot c n))]

/-- Neither special replacement of an by at (arvan, maghavan) is
licensed in this lexicon. The bha interface therefore suffices without
discarding any alternative from the preceding step. -/
theorem intact_prior (r : An) (e : B157.Suffix) :
    B157.prior e (.an r.front) = [.an r.front] ∧
    B157.nominal e (.an r.front) = B157.bhaStage e (.an r.front) := by
  cases r <;> cases e <;> exact ⟨rfl, rfl⟩

-- coverage: 6.4.133 | weak_an | Vocalization gives śun and yūn only in bha, including the ṅi slot.
-- coverage: 6.4.134 | weak_an | Ordinary weak rājan loses a before a vowel outside the locative singular.
-- coverage: 6.4.136 | weak_an | In the locative singular rājan preserves the deletion and retention paths.
-- coverage: 6.4.137 | weak_an | The tm cluster protects the a of ātman, including in the optional ṅi context.
theorem weak_an (c : Case) (n : Count) :
    let weak := (slot c n).bha
    bases c n (.anStem .king) =
      (if weak then if c = .loc ∧ n = .sg then ["rAjn","rAjan"] else ["rAjn"]
       else ["rAjan"]) ∧
    bases c n (.anStem .self) = ["Atman"] ∧
    bases c n (.anStem .dog) = [if weak then "Sun" else "Svan"] ∧
    bases c n (.anStem .youth) = [if weak then "yUn" else "yuvan"] := by
  cases c <;> cases n <;> decide

-- coverage: 1.1.64 | ti_window | The final i and n form the whole ṭi for any preceding sequence.
-- connects: Panini.Batch.B004 | Panini.Batch.B164 | ti_window | The suffix recovered by the final-vowel scan is precisely the part removed by dropTi.
theorem ti_window (pre : List Char) :
    B004.ti (pre ++ ['i','n']) = some ['i','n'] ∧
    B164.dropTi (pre ++ ['i','n']) = pre := by
  refine ⟨(B004.penult_starts_ti pre 'i' 'n' (by decide) (by decide)).2, ?_⟩
  simp [B164.dropTi, B164.vowel]

-- coverage: 7.1.85 | in_history | In the two lexical in stems, su alone replaces final n by ā before later merger.
-- coverage: 7.1.86 | in_history | Strong i gives a even when the original final n was replaced.
-- coverage: 7.1.87 | in_history | Strong pathin and mathin also substitute nth for th.
-- coverage: 7.1.88 | in_history | A weak vowel suffix drops exactly the final in, while a weak consonant suffix keeps it at this stage.
-- connects: Panini.Batch.B004 | Panini.Batch.B164 | in_history | Recover the entire original lexical stem by restoring the independently computed ṭi in the bha branch.
theorem in_history (r : In) (c : Case) (n : Count) :
    let e := slot c n
    let pre := [r.first,'a','T']
    B164.beforeSu r.raw e = pre ++ ['i', if e.su then 'A' else 'n'] ∧
    B164.inStem r.raw e =
      (if e.strong then [r.first,'a','n','T','a', if e.su then 'A' else 'n']
       else if e.bha then pre else r.raw) ∧
    (e.bha = true → (B004.ti r.raw).map (B164.inStem r.raw e ++ ·) = some r.raw) := by
  cases r <;> cases c <;> cases n <;> decide

/-- Re-running lexical eligibility on the edited stem would lose
the strong operations, even though the slot has not changed. -/
theorem reclassification_fails (r : In) :
    let e := slot .nom .sg
    B164.inStem (B164.beforeSu r.raw e) e = B164.beforeSu r.raw e ∧
    B164.inStem (B164.beforeSu r.raw e) e ≠ B164.inStem r.raw e := by
  cases r <;> decide

/-- Lengthening sees the current an. In particular, the non-su strong
forms of pathin and mathin have already replaced i by a. Weak forms
never pass to the strong operation. -/
def grade (c : Case) (n : Count) (s : String) : List String :=
  match strongEnding c n with
  | none => [s]
  | some e => B151.noun .ordinary e s

def merge (w : List Char) : List Char :=
  match w.reverse with
  | 'A' :: 'a' :: rest => B128.homogeneous rest.reverse .a .short .a .long []
  | _ => w

def strengthened (r : Lexeme) (c : Case) (n : Count) : List (List Char) :=
  ((bases c n r).flatMap (grade c n)).map fun w => merge w.toList

-- coverage: 6.4.8 | lengthen_an | For any non-restricted an stem, lengthen a exactly in the five strong non-address slots.
-- connects: Panini.Batch.B151 | Panini.Batch.B164 | lengthen_an | The same strong flag predicts the actual length rule after lexical changes.
theorem lengthen_an (pre : List Char) (c : Case) (n : Count)
    (h : B151.restrictedN 'a' pre.reverse = false) :
    grade c n (String.mk (pre ++ ['a','n'])) =
      [String.mk (pre ++ [if (slot c n).strong then 'A' else 'a', 'n'])] := by
  cases c <;> cases n <;> first | rfl |
    simp [grade, strongEnding, B151.noun, B151.nominal, B151.nominalRule, B151.strong,
      B151.strongRule, B151.beforeStrongN, h, B151.revWord, B151.Change.run,
      B151.longAt, B151.lengthen, B151.spell, slot, B164.Slot.strong]

-- coverage: 6.1.101 | strong_in | Merge a and ā in the su branch while the remaining strong slots lengthen the penult and retain n.
-- connects: Panini.Batch.B164 | Panini.Batch.B128 | strong_in | The two vowels produced by lexical strong operations merge only in nominative singular.
-- connects: Panini.Batch.B164 | Panini.Batch.B151 | strong_in | The non-su strong bases undergo lengthening as an stems after th and i substitution.
theorem strong_in (r : In) (c : Case) (n : Count) (h : (slot c n).strong = true) :
    let e := slot c n
    let p := [r.first,'a','n','T']
    let w := String.mk (B164.inStem r.raw e)
    (e.su = true → B128.homogeneous p .a .short .a .long [] = p ++ ['A']) ∧
    (e.su = false → ((strongEnding c n).toList.flatMap fun ending => B151.noun .ordinary ending w) =
      [String.mk (p ++ ['A','n'])]) ∧
    strengthened (.inStem r) c n = [p ++ (if e.su then ['A'] else ['A','n'])] := by
  cases r <;> cases c <;> cases n <;> first | decide | contradiction

/-!
## The stem boundary

For su the ending decision depends on the edited stem. The long ā of
the pathin group is masculine and does not license the special feminine
su loss. In the an group the last n causes su loss and is itself lost
at the resulting word edge. Before the weak consonant endings, pada
status of the stem independently licenses n loss.
* https://avg-sanskrit.org/sutras/6-1-68.html
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.7.htm
-/

def residue (citation : String) (left : List Char) : List Char :=
  if citation = "su" then
    let last := if left.getLast? = some 'n' then B126.Phone.p .n else .aa
    (B126.endingResidue last .neither .su [.p .s]).map (fun ph => B175.code ph.radical)
  else body citation

def boundary (c : Case) (n : Count) (left : List Char) : List Char :=
  match left.reverse with
  | 'n' :: rest =>
    let atEdge := decide (status c n = some .pada) || (residue (B063.sup c n) left).isEmpty
    rest.reverse ++ (B185.nLopa ⟨[], .n⟩ true atEdge .other).map B175.code
  | _ => left

-- coverage: 6.1.68 | su_host | Nonvocative su drops after n, while the masculine long ā produced in pathin and mathin leaves s.
-- connects: Panini.Batch.B164 | Panini.Batch.B126 | su_host | The lexical substitute changes the left neighbor and reverses the ending decision.
theorem su_host (r : In) (pre : List Char) :
    residue "su" (pre ++ ['n']) = [] ∧ residue "su" (pre ++ ['A']) = ['s'] ∧
    B126.endingResidue .aa .neither .su [.p .s] = [.p .s] ∧
    residue "su" r.raw = [] ∧
    residue "su" (merge (B164.inStem r.raw (slot .nom .sg))) = ['s'] := by
  have afterN : residue "su" (pre ++ ['n']) = [] := by
    simp only [residue, List.getLast?_append, List.getLast?_singleton, Option.some_or]
    rfl
  have afterA : residue "su" (pre ++ ['A']) = ['s'] := by
    simp only [residue, List.getLast?_append, List.getLast?_singleton, Option.some_or]
    rfl
  exact ⟨afterN, afterA, rfl, by cases r <;> decide⟩

-- coverage: 8.2.7 | n_boundary | An actual final n drops after su loss or before a weak consonant ending, surviving at every other slot.
-- connects: Panini.Batch.B013 | Panini.Batch.B185 | n_boundary | Pada status supplies the nominal boundary before bh and locative plural s independently of su loss.
theorem n_boundary (pre : List Char) (c : Case) (n : Count) :
    let atEdge := status c n = some .pada ∨ B063.sup c n = "su"
    B185.nLopa ⟨[], .n⟩ true (decide atEdge) .other = (if atEdge then [] else [.n]) ∧
    boundary c n (pre ++ ['n']) = (if atEdge then pre else pre ++ ['n']) := by
  dsimp only
  have he : (residue (B063.sup c n) (pre ++ ['n'])).isEmpty =
      decide (B063.sup c n = "su") := by
    by_cases h : B063.sup c n = "su"
    · rw [h, (su_host .road pre).1]
      rfl
    · have hne : (body (B063.sup c n)).isEmpty = false := by cases c <;> cases n <;> decide
      rw [residue, if_neg h, hne, decide_eq_false h]
  simp only [boundary, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.reverse_reverse, he]
  cases c <;> cases n <;> first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, List.append_nil pre⟩

/-- The only ṣatva targets inside a suffix here are at the start
of locative plural su. The immediately preceding a or i suffices.
B194 expects left context with the closest phone first. -/
def locativeEnding (left : List Char) : List Char :=
  let prev := match left.getLast? with
    | some 'i' => Sound.i | some 'n' => .n | _ => .a
  let result := B194.inflect .affix [.sound prev] [.sound .u]
  result.tail.filterMap fun
    | .sound x => some (B175.code x)
    | _ => none

-- coverage: 8.3.59 | locative_after_loss | In the locative plural, exposed i licenses ṣ of the suffix while exposed a retains s.
-- connects: Panini.Batch.B185 | Panini.Batch.B194 | locative_after_loss | Deletion of the final nasal exposes the actual vowel to the retroflexion test.
theorem locative_after_loss (pre : List Char) :
    B185.nLopa ⟨[.i], .n⟩ true true .other = [.i] ∧
    B194.inflect .affix [.sound .i] [.sound .u] =
      [.sound .i, .sound .«ṣ», .sound .u] ∧
    locativeEnding (boundary .loc .pl (pre ++ ['i'] ++ ['n'])) = ['z','u'] ∧
    locativeEnding (boundary .loc .pl (pre ++ ['a'] ++ ['n'])) = ['s','u'] ∧
    locativeEnding (pre ++ ['i','n']) = ['s','u'] := by
  rw [(n_boundary _ .loc .pl).2, (n_boundary _ .loc .pl).2]
  have hc : status .loc .pl = some .pada ∨ B063.sup .loc .pl = "su" := by decide
  rw [if_pos hc, if_pos hc]
  simp only [locativeEnding, List.getLast?_append, List.getLast?_singleton, Option.some_or]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The one palatal contact made by deletion of a in this lexicon
is j followed by dental n at the right of rāj-n. -/
def palatal (w : List Char) : List Char :=
  match w.reverse with
  | 'n' :: 'j' :: rev =>
    let pair := B199.contact .internal .palatal (.stop .third) .dental (.stop .nasal)
    rev.reverse ++ [B175.code pair.1, B175.code pair.2]
  | _ => w

-- coverage: 8.4.40 | royal_contact | The deletion path of rājan changes j-n to j-ñ while the retention path keeps n.
-- connects: Panini.Batch.B157 | Panini.Batch.B199 | royal_contact | Optional a deletion in ṅi determines whether palatal assimilation applies.
theorem royal_contact :
    B199.contact .internal .palatal (.stop .third) .dental (.stop .nasal) = (.j, .«ñ») ∧
    (B157.nominal .ni (.an "rAj")).map (fun w => String.mk (palatal w.toList)) =
      ["rAjY", "rAjan"] ∧
    (strengthened (.anStem .king) .loc .sg).map palatal =
      ["rAjY".toList, "rAjan".toList] := by decide

/-!
## Derivations and their inverse

Retain the original citation, the lexical alternative, the graded
stem and the actual members at the junction. The renderer covers the
SLP1 codes that occur here, including th, bh and au as single phones.
-/

def iast (w : List Char) : String :=
  String.join (w.map fun ch => match ch with
    | 'A' => "ā" | 'U' => "ū" | 'S' => "ś" | 'z' => "ṣ" | 'Y' => "ñ"
    | 'T' => "th" | 'B' => "bh" | 'O' => "au"
    | _ => String.singleton ch)

structure Trace where
  source : Lexeme
  grammaticalCase : Case
  number : Count
  citation : String
  chosen : String
  graded : String
  left : List Char
  right : List Char
  surface : String
  deriving Repr, DecidableEq

def finish (r : Lexeme) (c : Case) (n : Count) (chosen graded : String) : List Trace :=
  let w := merge graded.toList
  let citation := B063.sup c n
  let before := boundary c n w
  let right := if citation = "sup" then locativeEnding before else residue citation w
  let left := palatal before
  (Paradigm.pause (iast (left ++ right))).map fun s =>
    ⟨r, c, n, citation, chosen, graded, left, right, s⟩

def derive (r : Lexeme) (c : Case) (n : Count) : List Trace :=
  (bases c n r).flatMap fun chosen =>
    (grade c n chosen).flatMap (finish r c n chosen)

def forms (r : Lexeme) (c : Case) (n : Count) : List String :=
  (derive r c n).map Trace.surface

theorem history (r : Lexeme) (c : Case) (n : Count) (t : Trace)
    (h : t ∈ derive r c n) :
    t.source = r ∧ t.grammaticalCase = c ∧ t.number = n ∧
    t.citation = B063.sup c n ∧ t.chosen ∈ bases c n r ∧
    t.graded ∈ grade c n t.chosen ∧
    merge t.graded.toList ∈ strengthened r c n ∧
    t.surface ∈ Paradigm.pause (iast (t.left ++ t.right)) := by
  obtain ⟨chosen, hc, graded, hg, hf⟩ := List.mem_flatMap.mp h |>.imp
    (fun _ h => And.intro h.1 (List.mem_flatMap.mp h.2))
  unfold finish at hf
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hf
  exact ⟨rfl, rfl, rfl, rfl, hc, hg,
    List.mem_map_of_mem (List.mem_flatMap.mpr ⟨chosen, hc, hg⟩), hw⟩

def table (r : Lexeme) :=
  B063.allCells.map fun slot => forms r slot.1 slot.2

theorem king :
    table (.anStem .king) =
      [["rājā"], ["rājānau"], ["rājānaḥ"],
       ["rājānam"], ["rājānau"], ["rājñaḥ"],
       ["rājñā"], ["rājabhyām"], ["rājabhiḥ"],
       ["rājñe"], ["rājabhyām"], ["rājabhyaḥ"],
       ["rājñaḥ"], ["rājabhyām"], ["rājabhyaḥ"],
       ["rājñaḥ"], ["rājñoḥ"], ["rājñām"],
       ["rājñi","rājani"], ["rājñoḥ"], ["rājasu"]] := by decide

theorem road :
    table (.inStem .road) =
      [["panthāḥ"], ["panthānau"], ["panthānaḥ"],
       ["panthānam"], ["panthānau"], ["pathaḥ"],
       ["pathā"], ["pathibhyām"], ["pathibhiḥ"],
       ["pathe"], ["pathibhyām"], ["pathibhyaḥ"],
       ["pathaḥ"], ["pathibhyām"], ["pathibhyaḥ"],
       ["pathaḥ"], ["pathoḥ"], ["pathām"],
       ["pathi"], ["pathoḥ"], ["pathiṣu"]] := by decide

theorem dog :
    table (.anStem .dog) =
      [["śvā"], ["śvānau"], ["śvānaḥ"],
       ["śvānam"], ["śvānau"], ["śunaḥ"],
       ["śunā"], ["śvabhyām"], ["śvabhiḥ"],
       ["śune"], ["śvabhyām"], ["śvabhyaḥ"],
       ["śunaḥ"], ["śvabhyām"], ["śvabhyaḥ"],
       ["śunaḥ"], ["śunoḥ"], ["śunām"],
       ["śuni"], ["śunoḥ"], ["śvasu"]] := by decide

theorem youth :
    table (.anStem .youth) =
      [["yuvā"], ["yuvānau"], ["yuvānaḥ"],
       ["yuvānam"], ["yuvānau"], ["yūnaḥ"],
       ["yūnā"], ["yuvabhyām"], ["yuvabhiḥ"],
       ["yūne"], ["yuvabhyām"], ["yuvabhyaḥ"],
       ["yūnaḥ"], ["yuvabhyām"], ["yuvabhyaḥ"],
       ["yūnaḥ"], ["yūnoḥ"], ["yūnām"],
       ["yūni"], ["yūnoḥ"], ["yuvasu"]] := by decide

theorem self :
    table (.anStem .self) =
      [["ātmā"], ["ātmānau"], ["ātmānaḥ"],
       ["ātmānam"], ["ātmānau"], ["ātmanaḥ"],
       ["ātmanā"], ["ātmabhyām"], ["ātmabhiḥ"],
       ["ātmane"], ["ātmabhyām"], ["ātmabhyaḥ"],
       ["ātmanaḥ"], ["ātmabhyām"], ["ātmabhyaḥ"],
       ["ātmanaḥ"], ["ātmanoḥ"], ["ātmanām"],
       ["ātmani"], ["ātmanoḥ"], ["ātmasu"]] := by decide

theorem churn :
    table (.inStem .churn) =
      [["manthāḥ"], ["manthānau"], ["manthānaḥ"],
       ["manthānam"], ["manthānau"], ["mathaḥ"],
       ["mathā"], ["mathibhyām"], ["mathibhiḥ"],
       ["mathe"], ["mathibhyām"], ["mathibhyaḥ"],
       ["mathaḥ"], ["mathibhyām"], ["mathibhyaḥ"],
       ["mathaḥ"], ["mathoḥ"], ["mathām"],
       ["mathi"], ["mathoḥ"], ["mathiṣu"]] := by decide

/-- The suffix and phonology stages neither discard nor multiply
the lexical alternatives in any slot. -/
theorem alternatives (r : Lexeme) (c : Case) (n : Count) :
    (derive r c n).map Trace.chosen = bases c n r := by
  cases r <;> rename_i x <;> cases x <;> cases c <;> cases n <;> decide

theorem form_count (r : Lexeme) (c : Case) (n : Count) :
    (forms r c n).length =
      (if r = .anStem .king ∧ c = .loc ∧ n = .sg then 2 else 1) := by
  rw [forms, List.length_map, ← List.length_map (f := Trace.chosen), alternatives]
  cases r <;> rename_i x <;> cases x <;> cases c <;> cases n <;> decide

def analyse (r : Lexeme) (word : String) : List (Case × Count) :=
  B063.allCells.filter fun e => decide (word ∈ forms r e.1 e.2)

theorem analyse_iff (r : Lexeme) (word : String) (c : Case) (n : Count) :
    (c,n) ∈ analyse r word ↔ ∃ t ∈ derive r c n, t.surface = word := by
  have hall : (c,n) ∈ B063.allCells := by cases c <;> cases n <;> decide
  simp [analyse, hall, forms]

/-- Three slots give the same sound sequence under three different
underlying citations. Conversely one ṅi slot has two spellings. -/
theorem ambiguity :
    analyse (.inStem .road) "pathaḥ" = [(.acc,.pl), (.abl,.sg), (.gen,.sg)] ∧
    (analyse (.inStem .road) "pathaḥ").map (fun e => B063.sup e.1 e.2) =
      ["śas", "ṅasi", "ṅas"] ∧
    analyse (.anStem .king) "rājñi" = [(.loc,.sg)] ∧
    analyse (.anStem .king) "rājani" = [(.loc,.sg)] := by decide

theorem rejected :
    "panthā" ∉ forms (.inStem .road) .nom .sg ∧
    "pathinā" ∉ forms (.inStem .road) .instr .sg ∧
    "pathisu" ∉ forms (.inStem .road) .loc .pl ∧
    "rājāḥ" ∉ forms (.anStem .king) .nom .sg ∧
    "rājni" ∉ forms (.anStem .king) .loc .sg ∧
    "ātmni" ∉ forms (.anStem .self) .loc .sg ∧
    "yuvanā" ∉ forms (.anStem .youth) .instr .sg := by decide

end Panini.Derivation.StemAlternation
