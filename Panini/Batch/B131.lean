import Std

/-!
# Local udātta assignment, Aṣṭādhyāyī 6.1.161–180

The sūtra numbers follow the pinned text
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt .
Interpretation, exceptions and examples follow the Kāśikāvṛtti ad 6.1.161–180
https://sa.wikisource.org/wiki/काशिका/षष्ठोऽध्यायः/प्रथमः_पादः .
See also the Kāśikā and Nyāsa ad 6.1.168 and 6.1.180 at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.168.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.180.htm .

The output records the vowel nuclei in order, marking udātta with true.
False means only that this vowel does not bear the peak. Independent
svarita, later tonal processes and unrelated accent rules are outside
the model. Inputs are parsed morphemes, with their relevant allomorphs
supplied in SLP1. Consonants matter for classification but disappear in
the pitch trace. Each operation describes its own local contribution.
An absent result leaves the word to other rules. In particular we assume
other exclusions such as 6.1.182 have been screened separately.
-/

namespace Panini.Batch.B131

abbrev Nuclei := List Char
abbrev Trace := List (Char × Bool)

def isVowel (c : Char) : Bool := "aAiIuUfFxXeEoO".toList.contains c
def nuclei (s : String) : Nuclei := s.toList.filter isVowel
def low (c : Char) : Char × Bool := (c, false)
def high (c : Char) : Char × Bool := (c, true)
def flat (xs : Nuclei) : Trace := xs.map low

def firstHigh : Nuclei → Trace
  | [] => []
  | x :: xs => high x :: flat xs

def lastHigh (xs : Nuclei) : Trace := (firstHigh xs.reverse).reverse

def penultHigh (xs : Nuclei) : Trace :=
  match xs.reverse with
  | z :: ys => (low z :: firstHigh ys).reverse
  | [] => []

theorem lastHigh_snoc (xs : Nuclei) (x : Char) :
    lastHigh (xs ++ [x]) = flat xs ++ [high x] := by
  simp [lastHigh, firstHigh, flat]

theorem penultHigh_pair (xs : Nuclei) (x y : Char) :
    penultHigh (xs ++ [x, y]) = flat xs ++ [high x, low y] := by
  simp [penultHigh, firstHigh, flat]

/-- The central pattern emits exactly one high vowel. -/
theorem unique_high (xs ys : Nuclei) (x : Char) :
    (flat xs ++ high x :: flat ys).filter Prod.snd = [high x] := by
  have h (zs : Nuclei) : (flat zs).filter Prod.snd = [] := by
    induction zs with
    | nil => rfl
    | cons c cs ih => simp [flat, low] at ih ⊢
  simp [h, high]

theorem nuclei_preserved (xs ys : Nuclei) (x : Char) :
    (flat xs ++ high x :: flat ys).map Prod.fst = xs ++ x :: ys := by
  simp [flat, low, high, Function.comp_def]

/-! ## Loss, root accent and competing it-markers -/

inductive LossStage where
  | earlier | atAttachment
  deriving DecidableEq

/-- For 6.1.161 only a single final vowel is lost here, immediately on
attachment of the unaccented suffix. Earlier independent deletion cannot
license transfer. The input trace still includes the lost vowel. -/
def transfer (stage : LossStage) (stem ending : Trace) : Option Trace :=
  match stage, stem.reverse, ending with
  | .atAttachment, (_, true) :: rev, (x, false) :: tail =>
      if tail.all (fun p => !p.2) then some (rev.reverse ++ high x :: tail)
      else none
  | _, _, _ => none

-- coverage: 6.1.161 | transfer_first | A lost final acute promotes the first vowel of a wholly unaccented triggering suffix.
theorem transfer_first (xs ys : Nuclei) (lost next : Char) :
    transfer .atAttachment (flat xs ++ [high lost]) (flat (next :: ys)) =
      some (flat xs ++ high next :: flat ys) := by
  have h : (flat ys).all (fun p => !p.2) = true := by
    simp [flat, low, List.all_eq_true]
  change transfer _ _ (low next :: flat ys) = _
  simp [transfer, low, high, h]

example : transfer .atAttachment (lastHigh (nuclei "kumAra")) (flat (nuclei "I")) =
    some [low 'u', low 'A', high 'I'] := by decide
example : transfer .earlier [high 'a'] [low 'I'] = none ∧
    transfer .atAttachment [low 'a'] [low 'I'] = none ∧
    transfer .atAttachment [high 'a'] [low 'i', high 'a'] = none := by decide

def rootAccent (root rest : Nuclei) : Trace := lastHigh root ++ flat rest

-- coverage: 6.1.162 | root_last | The last vowel of a nonempty root alone bears udātta before an unstressed continuation.
theorem root_last (xs ys : Nuclei) (v : Char) :
    rootAccent (xs ++ [v]) ys = flat xs ++ high v :: flat ys := by
  simp [rootAccent, lastHigh_snoc]

example : rootAccent (nuclei "UrRo") (nuclei "ti") =
    [low 'U', high 'o', low 'i'] := by decide

inductive Family where
  | krt | taddhita
  deriving DecidableEq

inductive It where
  | c | k | nya
  deriving DecidableEq

/-- The marker list comes from upadeśa analysis. Here the suffix is
postposed. The only rival modeled is initial accent for ñit (6.1.197).
We distinguish the c+ñ combination in cphañ and k alone in phak.
Other mixed-marker conflicts are outside this fragment. -/
def marked (kind : Family) (its : List It) (base affix : Nuclei) : Option Trace :=
  if kind = .taddhita ∧ .c ∈ its then some (lastHigh (base ++ affix))
  else if .nya ∈ its then some (firstHigh (base ++ affix))
  else if .c ∈ its ∨ (kind = .taddhita ∧ .k ∈ its) then
    some (lastHigh (base ++ affix))
  else none

-- coverage: 6.1.163 | cit_final | A postposed c-marked kṛt selects the final vowel of the base-affix unit.
theorem cit_final (base xs : Nuclei) (v : Char) :
    marked .krt [.c] base (xs ++ [v]) = some (flat (base ++ xs) ++ [high v]) := by
  simp [marked, ← List.append_assoc, lastHigh_snoc]

-- coverage: 6.1.164 | cphany_priority | Taddhita c plus ñ gives final accent even when ñ alone would have given initial accent.
theorem cphany_priority (x y : Char) (xs ys : Nuclei) :
    marked .taddhita [.c, .nya] (x :: xs) (ys ++ [y]) =
        some (flat ((x :: xs) ++ ys) ++ [high y]) ∧
    marked .taddhita [.nya] (x :: xs) (ys ++ [y]) =
        some (high x :: flat (xs ++ ys ++ [y])) := by
  simp only [marked, List.mem_cons, List.not_mem_nil, or_false, or_true,
    and_self, if_true, reduceCtorEq, and_false, or_self, if_false]
  rw [← List.append_assoc, lastHigh_snoc]
  exact ⟨rfl, rfl⟩

-- coverage: 6.1.165 | kit_scope | A sole k marker gives suffix-final udātta for taddhita but does not license it for kṛt.
theorem kit_scope (base xs : Nuclei) (v : Char) :
    marked .taddhita [.k] base (xs ++ [v]) =
        some (flat (base ++ xs) ++ [high v]) ∧
    marked .krt [.k] base (xs ++ [v]) = none := by
  simp [marked, ← List.append_assoc, lastHigh_snoc]

example : marked .krt [.c] (nuclei "BAs") (nuclei "ura") =
    some [low 'A', low 'u', high 'a'] := by decide

/-! ## Inflection

We use a selection of non-neuter case forms with a single ending vowel.
The table gives the triplet number (one representative when syncretic),
the initial consonant if any, and the vowel after marker loss. Nām is
already augmented. In this selection only jas is sarvanāmasthāna.
The classification of a consonantal onset as jhal is relative to these
endings. No sandhi, augmentation or change of stem is implied by the table.
-/

inductive Sup where
  | jas | sas | taa | bhyaam | bhis | ne | bhyas | naam | su
  deriving DecidableEq

def Sup.profile : Sup → Nat × Option Char × Char
  | .jas => (1, none, 'a')
  | .sas => (2, none, 'a')
  | .taa => (3, none, 'A')
  | .bhyaam => (3, some 'B', 'A')
  | .bhis => (3, some 'B', 'i')
  | .ne => (4, none, 'e')
  | .bhyas => (4, some 'B', 'a')
  | .naam => (6, some 'n', 'A')
  | .su => (7, some 's', 'u')

def Sup.v (e : Sup) : Char := e.profile.2.2
def Sup.onset (e : Sup) : Option Char := e.profile.2.1
def Sup.weak (e : Sup) : Bool := decide (1 < e.profile.1)
def Sup.oblique (e : Sup) : Bool := decide (3 ≤ e.profile.1)
def Sup.jhal (e : Sup) : Bool := e.onset == some 'B' || e.onset == some 's'

theorem weak_cases (e : Sup) :
    e.weak = true ↔ e = .sas ∨ e.oblique = true := by
  cases e <;> decide

def endingPeak (stem : Nuclei) (ending : Char) : Trace := flat stem ++ [high ending]

/-- The optional accents are ordered stem first, ending second. -/
def alternatives (stem : Nuclei) (ending : Char) : List Trace :=
  [rootAccent stem [ending], endingPeak stem ending]

theorem two_distinct (xs : Nuclei) (v w : Char) :
    rootAccent (xs ++ [v]) [w] ≠ endingPeak (xs ++ [v]) w := by
  rw [root_last]
  simp [endingPeak, flat, high, low]

/-- The locative plural allomorph is tested before su. The vowel count
of the actual inflectional stem may differ from the count before su. -/
def simpleAccent (beforeSu : String) (actual : Nuclei) (e : Sup) : Option Trace :=
  if (nuclei beforeSu).length = 1 ∧ e.oblique then some (endingPeak actual e.v)
  else none

-- coverage: 6.1.168 | simple_iff | A selected third-or-later case ending is accented exactly when the stem before locative plural su has one vowel.
theorem simple_iff (beforeSu : String) (actual : Nuclei) (e : Sup) :
    simpleAccent beforeSu actual e = some (flat actual ++ [high e.v]) ↔
      (nuclei beforeSu).length = 1 ∧ 3 ≤ e.profile.1 := by
  simp [simpleAccent, endingPeak, Sup.oblique]

example : simpleAccent "vAk" (nuclei "vAc") .taa = some [low 'A', high 'A'] ∧
    simpleAccent "vAk" (nuclei "vAc") .sas = none ∧
    simpleAccent "rAja" (nuclei "rAjY") .taa = none := by decide

/-- The last member is supplied separately so that the vowel count
test ignores the first member. The exclusion concerns compounds formed
under the nitya heading, as explained by the Kāśikā on 6.1.169. -/
def compoundAccent (underNitya : Bool) (first : Nuclei) (last : Trace) (e : Sup) :
    List Trace :=
  match last with
  | [(v, true)] =>
    if !underNitya && e.oblique then alternatives (first ++ [v]) e.v else []
  | _ => []

-- coverage: 6.1.169 | optional_compound | A monosyllabic acute final member outside the nitya heading licenses two distinct accent locations in oblique cases.
theorem optional_compound (first : Nuclei) (v : Char) (e : Sup) (he : e.oblique = true) :
    compoundAccent false first [high v] e =
      [flat first ++ [high v, low e.v], flat first ++ [low v, high e.v]] ∧
    rootAccent (first ++ [v]) [e.v] ≠ endingPeak (first ++ [v]) e.v := by
  refine ⟨?_, two_distinct _ _ _⟩
  simp [compoundAccent, high, he, alternatives, root_last, endingPeak, flat]

example : compoundAccent true (nuclei "agni") [high 'i'] .taa = [] ∧
    compoundAccent false (nuclei "su") [low 'A'] .taa = [] ∧
    compoundAccent false (nuclei "su") [low 'a', high 'i'] .taa = [] := by decide

inductive Register where
  | vedic | ordinary
  deriving DecidableEq

/-- Añc is the parsed final root. For 6.1.171 we include five lexical
entries, omitting ūṭh and padādi. Final udātta is read off the input
stem trace, so the unaccented anaphoric idam does not qualify. -/
def weakAccent (reg : Register) (lex : String) (stem : Trace) (e : Sup) : Option Trace :=
  let vedicAnc := reg = .vedic ∧ lex = "aYc"
  let listed := lex ∈ ["idam", "ap", "pum", "rE", "div"] ∧
    stem.getLast?.map Prod.snd = some true
  if e.weak ∧ (vedicAnc ∨ listed) then some (endingPeak (stem.map Prod.fst) e.v)
  else none

-- coverage: 6.1.170 | anc_accusative | Vedic añc includes accusative plural śas among the weak endings and excludes nominative plural jas.
theorem anc_accusative (stem : Trace) :
    weakAccent .vedic "aYc" stem .sas = some (flat (stem.map Prod.fst) ++ [high 'a']) ∧
    weakAccent .vedic "aYc" stem .jas = none ∧
    weakAccent .ordinary "aYc" stem .sas = none := by
  simp [weakAccent, Sup.weak, Sup.profile, Sup.v, endingPeak]

-- coverage: 6.1.171 | listed_weak | For acute-final idam, ap, pum, rai and div, exactly the selected weak endings acquire the peak.
theorem listed_weak (reg : Register) (lex : String)
    (hl : lex ∈ ["idam", "ap", "pum", "rE", "div"]) (xs : Trace) (v : Char) (e : Sup) :
    weakAccent reg lex (xs ++ [high v]) e =
      (if e.weak then some (endingPeak (xs.map Prod.fst ++ [v]) e.v) else none) := by
  simp [weakAccent, hl, high]

example : weakAccent .ordinary "idam" [low 'A'] .bhyaam = none ∧
    weakAccent .ordinary "ap" [high 'a'] .sas = some [low 'a', high 'a'] := by decide

/-! ## Numerals

We evaluate the Vedic branch, leaving the ordinary-language optionality
of 6.1.181 outside the model. The lexical input is a saṃkhyā in its
citation form, with tisṛ and catasṛ distinguished from tri and catur.
For the ṣaṭ group we use the ṣ/n-final numerals of 1.1.24 only.
The stem trace in each call is the vowel sequence at this inflection.
-/

def numeralSeries (lex : String) : Bool :=
  ["tri", "tisf", "catur", "catasf"].contains lex ||
  lex.toList.getLast? == some 'z' || lex.toList.getLast? == some 'n'

def consonantal (lex : String) (stem : Nuclei) (e : Sup) : Option Trace :=
  if numeralSeries lex && e.onset.isSome then
    if e.jhal ∧ 3 ≤ stem.length + 1 then some (penultHigh (stem ++ [e.v]))
    else some (endingPeak stem e.v)
  else none

/-- Aṣṭā is singled out before the general jhal rule. Jas and śas have
the same remaining vowel but affect different constituents. -/
def numeralAccent (lex : String) (stem : Nuclei) (e : Sup) : Option Trace :=
  if lex = "tisf" ∧ e = .jas then some (endingPeak stem e.v)
  else if lex = "catur" ∧ e = .sas then some (rootAccent stem [e.v])
  else if lex = "azwan" ∧ stem.getLast? = some 'A' ∧ e.weak then
    some (endingPeak stem e.v)
  else consonantal lex stem e

-- coverage: 6.1.166 | tisr_jas | Among modeled numerals the surviving jas vowel receives this special accent exactly with tisṛ.
theorem tisr_jas (lex : String) (stem : Nuclei) :
    numeralAccent lex stem .jas = some (flat stem ++ [high 'a']) ↔ lex = "tisf" := by
  simp [numeralAccent, consonantal, Sup.onset, Sup.weak, Sup.profile, Sup.v, endingPeak]

-- coverage: 6.1.167 | catur_sas | Before śas the stem-final vowel of catur receives the accent, with catasṛ excluded.
theorem catur_sas (xs : Nuclei) (v : Char) :
    numeralAccent "catur" (xs ++ [v]) .sas = some (flat xs ++ [high v, low 'a']) ∧
    numeralAccent "catasf" (xs ++ [v]) .sas = none := by
  simp [numeralAccent, root_last, flat, consonantal, Sup.onset, Sup.profile, Sup.v]

example : numeralAccent "tisf" (nuclei "tisr") .jas = some [low 'i', high 'a'] ∧
    numeralAccent "catur" (nuclei "catur") .sas = some [low 'a', high 'u', low 'a'] :=
  by decide

-- coverage: 6.1.172 | long_eight | Long aṣṭā favors the weak ending even in a jhal environment where short aṣṭa has penultimate accent.
theorem long_eight (e : Sup) (he : e.jhal = true) :
    numeralAccent "azwan" (nuclei "azwA") e = some [low 'a', low 'A', high e.v] ∧
    numeralAccent "azwan" (nuclei "azwa") e = some [low 'a', high 'a', low e.v] := by
  cases e <;> revert he <;> decide

-- coverage: 6.1.179 | nasal_ending | The n-augmented genitive plural is consonant-initial but outside jhal, so the numeral rule accents its vowel for any stem length.
theorem nasal_ending (lex : String) (stem : Nuclei) :
    consonantal lex stem .naam = some (flat stem ++ [high 'A']) ↔
      numeralSeries lex = true := by
  simp [consonantal, Sup.onset, Sup.profile, Sup.jhal, Sup.v, endingPeak]

-- coverage: 6.1.180 | jhal_penult | In the Vedic branch, jhal shifts the numeral peak to the penult at three or more total vowels, subject to the long aṣṭā exception.
theorem jhal_penult (lex : String) (h : numeralSeries lex = true)
    (xs : Nuclei) (x y : Char) (e : Sup) (he : e.jhal = true) :
    consonantal lex (xs ++ [x, y]) e =
      some (flat (xs ++ [x]) ++ [high y, low e.v]) ∧
    consonantal lex [x] e = some [low x, high e.v] := by
  have ho : e.onset.isSome = true := by cases e <;> revert he <;> decide
  simp only [consonantal, h, ho, he, Bool.and_self, if_true, true_and,
    List.length_append, List.length_cons, List.length_nil]
  have hn : 3 ≤ xs.length + (0 + 1 + 1) + 1 := by omega
  rw [if_pos hn, List.append_assoc]
  have hp := penultHigh_pair (xs ++ [x]) y e.v
  rw [List.append_assoc] at hp
  exact ⟨congrArg some hp, rfl⟩

example : numeralAccent "paYcan" (nuclei "paYca") .bhis =
      some [low 'a', high 'a', low 'i'] ∧
    numeralAccent "paYcan" (nuclei "paYcA") .naam =
      some [low 'a', low 'A', high 'A'] ∧
    numeralAccent "zaz" (nuclei "zaq") .bhis = some [low 'a', high 'i'] ∧
    numeralAccent "tri" (nuclei "tri") .bhis = some [low 'i', high 'i'] := by decide

/-! ## The shared environment of 6.1.173–175

The word supplied to these functions is the participle or the input to
a licensed glide replacement. The accent index counts vowels from zero.
Nadī is illustrated by feminine ī. We do not derive eligibility for the
glide replacement or the morphological designation nadī here.
-/

inductive Following where
  | nadiI | inflection (e : Sup)

def Following.v : Following → Char
  | .nadiI => 'I'
  | .inflection e => e.v

def Following.eligible : Following → Bool
  | .nadiI => true
  | .inflection e => e.weak && e.onset.isNone

theorem selected_endings (e : Sup) :
    (Following.inflection e).eligible = true ↔ e = .sas ∨ e = .taa ∨ e = .ne := by
  cases e <;> decide

/-- We distinguish śatṛ forms ending in -at from those in -ant.
In this domain num is overtly realized as n. The accented vowel
in the first case must be the a immediately before t. -/
def participleAccent (letters : List Char) (accent : Nat) (f : Following) :
    Option Trace :=
  match letters.reverse with
  | 't' :: 'a' :: rest =>
    let xs := rest.reverse.filter isVowel
    if xs.length = accent ∧ f.eligible then some (endingPeak (xs ++ ['a']) f.v)
    else none
  | _ => none

-- coverage: 6.1.173 | participle_at | Only final-accented unaugmented -at in the -at versus -ant contrast promotes nadī ī or a weak vowel-initial ending.
theorem participle_at (base : List Char) (i : Nat) (f : Following) :
    participleAccent (base ++ ['a', 't']) i f =
      (if (base.filter isVowel).length = i ∧ f.eligible then
         some (flat (base.filter isVowel) ++ [low 'a', high f.v])
       else none) ∧
    participleAccent (base ++ ['a', 'n', 't']) i f = none := by
  simp [participleAccent, endingPeak, flat]

example : participleAccent "tudat".toList 1 .nadiI =
      some [low 'u', low 'a', high 'I'] ∧
    participleAccent "tudat".toList 1 (.inflection .taa) =
      some [low 'u', low 'a', high 'A'] ∧
    participleAccent "tudant".toList 1 .nadiI = none ∧
    participleAccent "dadat".toList 0 .nadiI = none ∧
    participleAccent "tudat".toList 1 (.inflection .bhis) = none := by decide

inductive Origin where
  | nominal | uung | verbalRoot
  deriving DecidableEq

def isIk (c : Char) : Bool := "iIuUfFxX".toList.contains c

/-- Valid SLP1 phonemes are assumed. The final ik vowel, replaced by
a semivowel, disappears from the nucleus sequence. It has to bear
the old peak, and its immediate predecessor must be consonantal. -/
def beforeGlide (letters : List Char) (accent : Nat) : Option Nuclei :=
  match letters.reverse with
  | v :: c :: rest =>
    let xs := rest.reverse.filter isVowel
    if isIk v ∧ isVowel c = false ∧ xs.length = accent then some xs else none
  | _ => none

/-- The ūṅ and verbal-root tests are intended for instrumental and
later inflections, as in the Kāśikā on 6.1.175. For those sources
other environments are left outside the candidate generator. -/
def glideAccent (src : Origin) (letters : List Char) (accent : Nat)
    (f : Following) : Option Trace :=
  if src = .nominal ∧ f.eligible then
    (beforeGlide letters accent).map (fun xs => endingPeak xs f.v)
  else none

-- coverage: 6.1.174 | accented_glide | In a nominal yaṇ substitution after a consonant, the disappearing acute ik transfers the peak to the eligible following vowel.
theorem accented_glide (base : List Char) (c v : Char)
    (hc : isVowel c = false) (hv : isIk v = true) (f : Following)
    (hf : f.eligible = true) :
    glideAccent .nominal (base ++ [c, v]) (base.filter isVowel).length f =
      some (flat (base.filter isVowel) ++ [high f.v]) := by
  simp [glideAccent, beforeGlide, hc, hv, hf, endingPeak]

-- coverage: 6.1.175 | glide_exclusions | Ūṅ and root origin prevent the promotion otherwise obtained for the same yaṇ before instrumental ṭā.
theorem glide_exclusions (base : List Char) (c v : Char)
    (hc : isVowel c = false) (hv : isIk v = true) :
    let letters := base ++ [c, v]
    let i := (base.filter isVowel).length
    glideAccent .nominal letters i (.inflection .taa) =
        some (flat (base.filter isVowel) ++ [high 'A']) ∧
    glideAccent .uung letters i (.inflection .taa) = none ∧
    glideAccent .verbalRoot letters i (.inflection .taa) = none := by
  exact ⟨accented_glide base c v hc hv (.inflection .taa) rfl, rfl, rfl⟩

example : glideAccent .nominal "kartf".toList 1 .nadiI =
      some [low 'a', high 'I'] ∧
    glideAccent .nominal "kartf".toList 0 .nadiI = none ∧
    glideAccent .nominal "ai".toList 1 (.inflection .taa) = none ∧
    glideAccent .uung "brahmabanDU".toList 3 (.inflection .ne) = none ∧
    glideAccent .verbalRoot "sakfllU".toList 2 (.inflection .taa) = none := by decide

/-! ## Matup and nām

For 6.1.176 we use the pre-inflectional vowel of matup. For 6.1.177
we restrict attention to stems undergoing the regular lengthening of
6.4.3, testing brevity on the pre-lengthening form as the commentary
requires. The vārttika cases re and tri and irregular lengthening are
outside this fragment. The accent index again counts from zero.
-/

def isShort (v : Char) : Bool := "aiufx".toList.contains v

def prolonged : Char → Char
  | 'a' => 'A'
  | 'i' => 'I'
  | 'u' => 'U'
  | 'f' => 'F'
  | 'x' => 'X'
  | c => c

/-- Require an immediately final short vowel. No intervening consonant
can be skipped, even when the penultimate segment is the last vowel. -/
def shortFinal (letters : List Char) (accent : Nat) : Option (Nuclei × Char) :=
  match letters.reverse with
  | v :: rest =>
    let xs := rest.reverse.filter isVowel
    if isShort v ∧ xs.length = accent then some (xs, v) else none
  | [] => none

inductive Augment where
  | absent | nut

def matupAccent (letters : List Char) (accent : Nat) (aug : Augment) : Option Trace :=
  match aug with
  | .nut => some (endingPeak (letters.filter isVowel) 'a')
  | .absent =>
    (shortFinal letters accent).map (fun p => endingPeak (p.1 ++ [p.2]) 'a')

-- coverage: 6.1.176 | matup_conditions | Matup gets the peak after a short final acute or with nuṭ, unlike a bare intervening consonant.
theorem matup_conditions (base : List Char) (v c : Char)
    (hv : isShort v = true) (hc : isShort c = false) :
    matupAccent (base ++ [v]) (base.filter isVowel).length .absent =
      some (flat (base.filter isVowel) ++ [low v, high 'a']) ∧
    matupAccent (base ++ [v, c]) (base.filter isVowel).length .absent = none ∧
    matupAccent (base ++ [v, c]) (base.filter isVowel).length .nut =
      some (flat ((base ++ [v, c]).filter isVowel) ++ [high 'a']) := by
  simp [matupAccent, shortFinal, hv, hc, endingPeak, flat]

example : matupAccent "agni".toList 1 .absent = some [low 'a', low 'i', high 'a'] ∧
    matupAccent "vasu".toList 0 .absent = none ∧
    matupAccent "marut".toList 1 .absent = none ∧
    matupAccent "akzan".toList 1 .nut = some [low 'a', low 'a', high 'a'] := by decide

def genitiveOptions (letters : List Char) (accent : Nat) (e : Sup) : List Trace :=
  match e, shortFinal letters accent with
  | .naam, some (xs, v) => alternatives (xs ++ [prolonged v]) e.v
  | _, _ => []

-- coverage: 6.1.177 | naam_after_lengthening | Regularly lengthened final short acutes allow distinct stem and genitive plural nām peaks.
theorem naam_after_lengthening (base : List Char) (v : Char) (hv : isShort v = true) :
    let xs := base.filter isVowel
    genitiveOptions (base ++ [v]) xs.length .naam =
      [flat xs ++ [high (prolonged v), low 'A'], flat xs ++ [low (prolonged v), high 'A']] ∧
    rootAccent (xs ++ [prolonged v]) ['A'] ≠ endingPeak (xs ++ [prolonged v]) 'A' := by
  refine ⟨?_, two_distinct _ _ _⟩
  simp [genitiveOptions, shortFinal, hv, alternatives, root_last, endingPeak,
    Sup.v, Sup.profile, flat]

example : genitiveOptions "agni".toList 1 .naam =
      [[low 'a', high 'I', low 'A'], [low 'a', low 'I', high 'A']] ∧
    genitiveOptions "kumArI".toList 2 .naam = [] ∧
    genitiveOptions "vasu".toList 0 .naam = [] ∧
    genitiveOptions "agni".toList 1 .su = [] := by decide

inductive Feminine where
  | ngii | aap
  deriving DecidableEq

def Feminine.v : Feminine → Char
  | .ngii => 'I'
  | .aap => 'A'

/-- A candidate for the positive branch of bahulam. The observed
distribution in Vedic passages is external. This does not generate
both accents freely at each occurrence. -/
def vedicNam (reg : Register) (base : Nuclei) (fem : Feminine) (e : Sup) :
    Option Trace :=
  if reg = .vedic ∧ fem = .ngii ∧ e = .naam then
    some (endingPeak (base ++ [fem.v]) e.v)
  else none

-- coverage: 6.1.178 | vedic_ngi_candidate | A Vedic ṅī stem plus nām licenses an ending-acute candidate distinct from the unshifted pattern, without predicting its distribution.
theorem vedic_ngi_candidate (base : Nuclei) :
    vedicNam .vedic base .ngii .naam = some (flat base ++ [low 'I', high 'A']) ∧
    vedicNam .vedic base .ngii .naam ≠ some (rootAccent (base ++ ['I']) ['A']) ∧
    vedicNam .ordinary base .ngii .naam = none ∧
    vedicNam .vedic base .aap .naam = none ∧
    vedicNam .vedic base .ngii .su = none := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · simp [vedicNam, endingPeak, flat, Feminine.v, Sup.v, Sup.profile]
  · exact fun h => two_distinct base 'I' 'A' (Option.some.inj h.symm)

/-- Kāśikā 6.1.178 illustrates the shift in bahvīnām pitā and its
absence in nadīnām pāre. The second trace is the unshifted comparison. -/
example : vedicNam .vedic (nuclei "bahv") .ngii .naam =
      some [low 'a', low 'I', high 'A'] ∧
    rootAccent (nuclei "nadI") ['A'] = [low 'a', high 'I', low 'A'] := by decide

end Panini.Batch.B131
