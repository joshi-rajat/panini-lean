import Panini.Batch.B008
import Panini.Batch.B092
import Panini.Batch.B146
import Panini.Batch.B158
import Panini.Batch.B170
import Panini.Derivation.WordAccent
import Panini.Derivation.Feminine
import Panini.Grammar.Paradigm

/-!
# Qualifying adjectives and conventional names, 4.4.87–97

Kāśikā on 4.4.82–97, including the named friend and the two mūla entries
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
On the distinct ya of dhenuṣyā, the instrumental alignment, the
nonliteral path and the compound extensions
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.89.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.91.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.92.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.97.htm
For the pāda comparison, short hṛd, and the accent exception after nau
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.83.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.3.50.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.213.htm

We query the senses and head nouns of the cited examples. Gender is the
agreement of the chosen referent (e.g. water or a river), not a general
restriction on the adjective. A count indexes ordinary direct inflection
at pause. This tests grammatical forms without assuming that every number
is usual for every referent. Independent accent is computed separately
for the yat derivative before agreement or sandhi. Only the compound
extensions of sītā and hala specified below are included.
-/

namespace Panini.Derivation.Qualities

open Panini.Batch Panini.Grammar Panini.Integration
open B160 (Direct Count)
open B092 (Case Suffix)

inductive Gender where
  | masc | neuter | fem
  deriving DecidableEq, Repr

inductive First where
  | none | two | three | parama | uttama
  deriving DecidableEq, Repr

def First.slp : First → String
  | .none => "" | .two => "dvi" | .three => "tri"
  | .parama => "parama" | .uttama => "uttama"

/-- A closed stock of paraphrases for reverse lookup. Dust and gravel
keep distinct inputs pada and pāda. The escort and talk readings compare
janī and jana. Sītā and hala can occur as final members. -/
inductive Reading where
  | dust | gravel | crop | pledge | hearth
  | water | river | friend | reward | poison | price | cloth
  | field (first : First) | comparable
  | law | path | purpose | justice
  | will | son | country | forest | mantra
  | making | talk | till (first : First) | escort
  deriving DecidableEq, Repr

structure Site where
  base : String
  sense : B092.Sense
  gender : Gender
  first : First := .none

def site : Reading → Site
  | .dust => {base := "pada", sense := .leavesPrint .yielding, gender := .masc}
  | .gravel => {base := "pAda", sense := .pierces .gravel, gender := .fem}
  | .crop => {base := "mUla", sense := .harvest false, gender := .masc}
  | .pledge => {base := "Denu", sense := .given true true, gender := .fem}
  | .hearth => {base := "gfhapati", sense := .associated .household, gender := .masc}
  | .water => {base := "nO", sense := .byMeans .crossable, gender := .neuter}
  | .river => {base := "nO", sense := .byMeans .crossable, gender := .fem}
  | .friend => {base := "vayas", sense := .byMeans .friendSameAge, gender := .masc}
  | .reward => {base := "Darma", sense := .byMeans .attainable, gender := .neuter}
  | .poison => {base := "viza", sense := .byMeans .punishable, gender := .masc}
  | .price => {base := "mUla", sense := .byMeans .subordinated, gender := .neuter}
  | .cloth => {base := "mUla", sense := .byMeans .equalValue, gender := .masc}
  | .field x => ⟨"sItA", .byMeans .joined, .neuter, x⟩
  | .comparable => {base := "tulA", sense := .byMeans .comparable, gender := .neuter}
  | .law => {base := "Darma", sense := .adheres false, gender := .neuter}
  | .path => {base := "paTin", sense := .adheres false, gender := .neuter}
  | .purpose => {base := "arTa", sense := .adheres false, gender := .neuter}
  | .justice => {base := "nyAya", sense := .adheres false, gender := .neuter}
  | .will => {base := "Candas", sense := .produced .workOfWill, gender := .masc}
  | .son => {base := "uras", sense := .produced .son, gender := .masc}
  | .country => {base := "hfdaya", sense := .dear .country, gender := .masc}
  | .forest => {base := "hfdaya", sense := .dear .forest, gender := .neuter}
  | .mantra => {base := "hfdaya", sense := .binds true, gender := .masc}
  | .making => {base := "mata", sense := .genitive .making, gender := .neuter}
  | .talk => {base := "jana", sense := .genitive .talk, gender := .masc}
  | .till x => ⟨"hala", .genitive .ploughing, .masc, x⟩
  | .escort => {base := "janI", sense := .carries .groomFriend, gender := .fem}

/-- SLP1 to IAST on the letters of this inventory, preserving au as a
single sound for phonological operations until the point of display. -/
def render (xs : List Char) : String := String.join (xs.map fun c => match c with
  | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'O' => "au" | 'f' => "ṛ"
  | 'T' => "th" | 'D' => "dh" | 'C' => "ch" | 'z' => "ṣ" | _ => String.singleton c)

def name (r : Reading) := render (site r).base.toList
def source (r : Reading) := B092.source (site r).sense

/-- The first-member extension is limited to the cited examples. In
particular we test only dvi and tri with hala. -/
def admitted : Reading → Bool
  | .till .parama | .till .uttama => false
  | _ => true

def choose (r : Reading) (c : Case) : List Suffix :=
  if admitted r then B092.suffixes (name r) c (site r).sense else []

def available : Reading → List Suffix
  | .pledge => [.yaWithSh]
  | .hearth => [.nya]
  | .son => [.aN,.yat]
  | .till .parama | .till .uttama => []
  | _ => [.yat]

private theorem selected (r : Reading) :
    (if admitted r then B092.select (name r) (site r).sense else []) = available r := by
  cases r with
  | field x | till x => cases x <;> decide
  | _ => decide

theorem choose_eq (r : Reading) (c : Case) :
    choose r c = if c = source r then available r else [] := by
  rw [← selected]
  unfold choose B092.suffixes source
  split <;> simp

-- coverage: 4.4.94 | alternative | Only the son produced from uras takes two suffixes in the comparison. Both require the instrumental.
theorem alternative (r : Reading) (c : Case) :
    (choose r c).length = 2 ↔ r = .son ∧ c = .ins := by
  have h : (available r).length = 2 ↔ r = .son := by
    cases r with
    | field x | till x => cases x <;> decide
    | _ => decide
  rw [choose_eq]
  split
  · rename_i eq
    rw [h]
    exact ⟨fun hr => ⟨hr, by subst r; exact eq⟩, And.left⟩
  · rename_i ne
    simp
    rintro rfl rfl
    exact ne rfl


/-! ## The two ordered correspondences and their boundaries -/

def bases91 := ["nau","vayas","dharma","viṣa","mūla","mūla","sītā","tulā"]
def senses91 : List B092.By :=
  [.crossable,.friendSameAge,.attainable,.punishable,.subordinated,.equalValue,.joined,.comparable]

-- coverage: 1.3.10 | alignment | Both ordered groups preserve the positions of the words and their intended readings.
-- coverage: 4.4.91 | alignment | All eight instrumental correspondences are indexed, retaining the repeated mūla as two separate slots.
-- coverage: 4.4.97 | alignment | Each of three genitive terms has its own action in the ordered list.
-- connects: Panini.Batch.B008 | Panini.Batch.B092 | alignment | The equal-length check and index test recover both original pair tables without discarding the duplicate.
theorem alignment :
    (∀ (j : Nat) w r, B092.pairs91[j]? = some (w,r) ↔
      bases91[j]? = some w ∧ senses91[j]? = some r) ∧
    (∀ (j : Nat) w r, B092.pairs97[j]? = some (w,r) ↔
      ["mata","jana","hala"][j]? = some w ∧
      [B092.Of.making,.talk,.ploughing][j]? = some r) ∧
    B008.assign bases91.eraseDups senses91 = none := by
  have h₁ : B008.assign bases91 senses91 = some B092.pairs91 := by decide
  have h₂ : B008.assign ["mata","jana","hala"] [B092.Of.making,.talk,.ploughing] =
      some B092.pairs97 := by decide
  exact ⟨(B008.ordered_assignment h₁).2.2, (B008.ordered_assignment h₂).2.2, by decide⟩

-- coverage: 4.4.87 | controls | A visible footprint requires yielding ground, excluding both extremes.
-- coverage: 4.4.88 | controls | Only the uprooting reading of the crop permits this nominative route.
-- coverage: 4.4.90 | controls | Among three fires only the household fire is selected.
-- coverage: 4.4.93 | controls | Chandas means will here. Metre fails to license the derivative.
-- coverage: 4.4.95 | controls | The selected dear places exclude a dear son.
-- coverage: 4.4.96 | controls | Ordinary binding fails the Vedic mantra condition.
theorem controls :
    choose .dust .nom = [.yat] ∧
    B092.suffixes (name .dust) .nom (.leavesPrint .dry) = [] ∧
    B092.suffixes (name .dust) .nom (.leavesPrint .runny) = [] ∧
    choose .crop .nom = [.yat] ∧ B092.suffixes (name .crop) .nom (.harvest true) = [] ∧
    choose .hearth .ins = [.nya] ∧
    B092.suffixes (name .hearth) .ins (.associated .southern) = [] ∧
    B092.suffixes (name .hearth) .ins (.associated .offering) = [] ∧
    choose .friend .ins = [.yat] ∧
    B092.suffixes (name .friend) .ins (.byMeans .enemySameAge) = [] ∧
    choose .path .abl = [.yat] ∧ B092.suffixes (name .path) .abl (.adheres true) = [] ∧
    choose .will .ins = [.yat] ∧
    B092.suffixes (name .will) .ins (.produced .metricalWork) = [] ∧
    B092.suffixes (name .son) .ins (.produced .pleasure) = [] ∧
    choose .country .gen = [.yat] ∧ B092.suffixes (name .forest) .gen (.dear .son) = [] ∧
    choose .mantra .gen = [.yat] ∧ B092.suffixes (name .mantra) .gen (.binds false) = [] := by
  decide +kernel

/-! ## Deriving the pre-suffix sounds and the visible stem -/

def grade : Suffix → B170.Marker
  | .aN | .Na => .nit
  | .nya | .khanj => .nyit
  | .Thak => .kit
  | _ => .plain

def special (s : String) : List Char :=
  match s with
  | "hfdaya" =>
    ((B146.heart .yat).headD "").toList.map fun c => if c = 'ṛ' then 'f' else c
  | "pAda" => ((B146.padaStems .foot (.yat .pierces)).headD "").toList
  | "nO" =>
    if B126.beforeY ⟨.internal,.nominal,some 0⟩ (.p .au) = [.aa,.p .v] then
      ['n','A','v'] else s.toList
  | _ => s.toList

def front (r : Reading) (a : Suffix) : List Char :=
  let t := site r
  let old := if a = .yat then special t.base else t.base.toList
  let strong := B170.strengthen (.taddhita (grade a) false) old
  let edited := if a = .yaWithSh then strong ++ ['z'] else
    B158.aiEdit (.tad .other) (B158.nEdit (.tad .other) strong)
  t.first.slp.toList ++ edited

/-- The three y suffixes remain separate in the analysis. For the
stipulated cow name the supplied ṣ is already in the preceding part. -/
def body (r : Reading) (a : Suffix) : String :=
  render (front r a ++ (match a with
    | .yat | .nya | .yaWithSh => ['y']
    | .Thak => ['i','k']
    | .khanj => ['I','n']
    | _ => []))

def stem (r : Reading) (a : Suffix) :=
  body r a ++ if a = .yaWithSh then "ā" else "a"

def stems (r : Reading) (c : Case) := (choose r c).map (stem r)

-- coverage: 6.3.50 | agreement | Both the dear-place reading and the binding mantra require hṛd before yat.
-- coverage: 6.3.53 | agreement | Piercing the foot supplies pad in the accusative contrast with a footprint.
-- coverage: 6.4.144 | agreement | The n-final pathin loses its ṭi in the corresponding yat derivation.
-- coverage: 6.4.148 | agreement | The ordinary final vowel edit applies to a, ā, i and ī members of the sample.
-- coverage: 6.1.79 | agreement | The y of yat converts final au of nau to āv before the shared exponent.
-- coverage: 7.2.117 | agreement | Initial strengthening accompanies the marked suffixes on uras and gṛhapati.
-- connects: Panini.Batch.B092 | Panini.Batch.B146 | agreement | The independent heart and foot substitutions reproduce the selected yat stems.
-- connects: Panini.Batch.B092 | Panini.Batch.B158 | agreement | Final edits agree with the local examples, preserving the prefix in the compound extensions.
-- connects: Panini.Batch.B092 | Panini.Batch.B170 | agreement | The marked cases strengthen the initial vowel independently of the shared y in the spelled form.
theorem agreement (r : Reading) (c : Case) (h : admitted r = true) :
    stems r c = (B092.forms (name r) c (site r).sense).map ((site r).first.slp ++ ·) := by
  by_cases hc : c = source r
  · subst c
    cases r with
    | field x | till x => cases x <;> first | contradiction | decide
    | _ => decide
  · have hcase : c ≠ B092.source (site r).sense := hc
    simp [stems, choose_eq, hc, B092.forms, B092.suffixes, hcase]

-- coverage: 4.4.91 | field_extension | Parameterized sītā-final terms retain yat, with full first member preserved.
-- coverage: 4.4.97 | field_extension | The stated numerical compounds give dvihalya and trihalya under the hala rule.
theorem field_extension (x : First) :
    stems (.field x) .ins = [x.slp ++ "sītya"] ∧
    (x ∈ [First.none,.two,.three] → stems (.till x) .gen = [x.slp ++ "halya"]) := by
  cases x <;> decide


/-! ## Independent accent of the selected yat alternative -/

def predicted (r : Reading) : B132.Pattern :=
  let k := B132.nuclei (String.mk (front r .yat))
  if name r ≠ "nau" ∧ k = 1 then [.udatta,.low]
  else B132.lows k ++ [.svarita]

def accented (r : Reading) (c : Case) : List (String × B132.Pattern) :=
  if .yat ∈ choose r c then
    (WordAccent.readSLP (name r) (String.mk (front r .yat)) .yat).map WordAccent.display
  else []

-- coverage: 6.1.185 | accent_eq | Overt yat retains final independent svarita in the sample outside the two-vowel exception.
-- coverage: 6.1.213 | accent_eq | A two-vowel yat derivative except that of nau has initial udātta. Count from the edited stem, including hṛd rather than hṛdaya.
-- connects: Panini.Batch.B092 | Panini.Derivation.WordAccent | accent_eq | Only selected yat reaches the accent engine. Its output agrees in spelling and places the peak according to realized width and source.
theorem accent_eq (r : Reading) (c : Case) :
    accented r c = if .yat ∈ choose r c then [(stem r .yat,predicted r)] else [] := by
  unfold accented
  split
  · rename_i h
    rw [choose_eq] at h
    split at h
    · cases r with
      | field x | till x => cases x <;> first | contradiction | decide +kernel
      | _ => first | contradiction | decide +kernel
    · contradiction
  · rfl

theorem accent_contrasts :
    accented .water .ins = [("nāvya",[.low,.svarita])] ∧
    accented .country .gen = [("hṛdya",[.udatta,.low])] ∧
    accented .friend .ins = [("vayasya",[.low,.low,.svarita])] ∧
    accented (.field .none) .ins = [("sītya",[.udatta,.low])] ∧
    accented (.field .two) .ins = [("dvisītya",[.low,.low,.svarita])] ∧
    accented .son .ins = [("urasya",[.low,.low,.svarita])] ∧
    accented .pledge .citation = [] := by
  simp only [accent_eq, choose_eq]
  decide +kernel

/-! ## Gender of the head and direct forms of the derivative -/

def inflect (b : String) (g : Gender) (d : Direct) (n : Count) : List String :=
  match g with
  | .masc => Paradigm.forms b .masc (Feminine.row d) (Feminine.column n)
  | .neuter => Paradigm.forms b .neuter (Feminine.row d) (Feminine.column n)
  | .fem => Feminine.inflect b .tap d n

def endings (live : Bool) (g : Gender) (d : Direct) (n : Count) : List String :=
  match g with
  | .masc => Paradigm.tails .masc live (Feminine.row d) (Feminine.column n)
  | .neuter => Paradigm.tails .neuter live (Feminine.row d) (Feminine.column n)
  | .fem => [Feminine.tail .tap d n]

theorem inflect_eq (b : String) (g : Gender) (d : Direct) (n : Count) :
    inflect b g d n =
      (endings (Retroflex.nasalAfter b == 'R') g d n).map (b ++ ·) := by
  cases g with
  | fem => exact Feminine.inflect_eq b .tap d n
  | _ => rfl

def coincidence (g h : Gender) (d : Direct) (n : Count) : Bool :=
  match g,h with
  | .masc,.neuter | .neuter,.masc => d == .acc && n == .sg
  | .masc,.fem | .fem,.masc => d == .nom && n == .pl
  | .neuter,.fem | .fem,.neuter => n == .du
  | _,_ => true

-- connects: Panini.Derivation.Feminine | Panini.Grammar.Paradigm | coincident | Exact same-cell comparison of the three paradigms includes the neuter and feminine dual in e and the shared masculine and feminine nominative plural.
theorem coincident (b : String) (g h : Gender) (d : Direct) (n : Count) :
    inflect b g d n = inflect b h d n ↔ coincidence g h d n = true := by
  have cancel (xs ys : List String) : xs.map (b ++ ·) = ys.map (b ++ ·) ↔ xs = ys := by
    have hinj (x y : String) : b ++ x = b ++ y ↔ x = y := by
      constructor
      · intro hxy
        have hd := congrArg String.data hxy
        simp only [String.data_append] at hd
        exact congrArg String.mk (List.append_cancel_left hd)
      · rintro rfl
        rfl
    induction xs generalizing ys with
    | nil => cases ys <;> simp
    | cons x xs ih => cases ys <;> simp [hinj, ih]
  rw [inflect_eq, inflect_eq, cancel]
  cases (Retroflex.nasalAfter b == 'R') <;> cases g <;> cases h <;> cases d <;> cases n <;> decide

def forms (r : Reading) (c : Case) (d : Direct) (n : Count) :=
  (choose r c).flatMap fun a => inflect (body r a) (site r).gender d n


theorem same_yat (r s : Reading) (hr : available r = [.yat]) (hs : available s = [.yat])
    (hb : body r .yat = body s .yat) (d : Direct) (n : Count) :
    forms r (source r) d n = forms s (source s) d n ↔
      coincidence (site r).gender (site s).gender d n = true := by
  simp only [forms, choose_eq, if_true, hr, hs, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, hb, coincident]

-- coverage: 4.4.82 | converging_bases | Janī with the escort reading and jana with the talk reading meet in the nominative plural.
-- coverage: 4.4.83 | converging_bases | Pāda as pierced by gravel yields the same padya as a visible footprint, with the two genders meeting in the nominative plural.
-- coverage: 4.4.87 | converging_bases | The footprint and piercing histories yield identical forms in precisely one matching direct cell for dust and gravel.
-- coverage: 4.4.97 | converging_bases | Masculine jalpa agrees with the genitive derivation from jana, unlike the feminine escort term.
-- connects: Panini.Batch.B146 | Panini.Derivation.Feminine | converging_bases | Foot shortening creates the stem collision. Feminine agreement with śarkarā restricts its surface extent.
theorem converging_bases (d : Direct) (n : Count) :
    (forms .dust .nom d n = forms .gravel .acc d n ↔ d = .nom ∧ n = .pl) ∧
    (forms .talk .gen d n = forms .escort .acc d n ↔ d = .nom ∧ n = .pl) ∧
    (forms .water .ins d n = forms .river .ins d n ↔ n = .du) := by
  have h₁ := same_yat .dust .gravel rfl rfl (by decide) d n
  have h₂ := same_yat .talk .escort rfl rfl (by decide) d n
  have h₃ := same_yat .water .river rfl rfl (by decide) d n
  refine ⟨h₁.trans ?_,h₂.trans ?_,h₃.trans ?_⟩ <;> cases d <;> cases n <;> decide

-- coverage: 4.4.88 | mula_readings | Crops agree with the equal-value cloth example in every direct cell despite different source cases.
-- coverage: 4.4.91 | mula_readings | The two instrumental mūla readings compare as neuter price and masculine cloth. Their matching direct cells coincide only in the accusative singular.
-- connects: Panini.Batch.B092 | Panini.Grammar.Paradigm | mula_readings | Source case alone fails to separate the repeated mūla. Agreement supplies a second discriminator.
theorem mula_readings (d : Direct) (n : Count) :
    forms .crop .nom d n = forms .cloth .ins d n ∧
    (forms .price .ins d n = forms .cloth .ins d n ↔ d = .acc ∧ n = .sg) := by
  refine ⟨(same_yat .crop .cloth rfl rfl (by decide) d n).mpr rfl, ?_⟩
  apply (same_yat .price .cloth rfl rfl (by decide) d n).trans
  cases d <;> cases n <;> decide

-- coverage: 4.4.92 | same_words | Instrumental attainment and ablative adherence yield dharmya for the same neuter agreement, with different required source cases.
-- coverage: 4.4.95 | same_words | Masculine deśa and neuter vana have just one common matching direct form of hṛdya.
-- coverage: 4.4.96 | same_words | The Vedic mantra and the masculine dear-place examples are indistinguishable by agreement, source case and independent accent.
-- connects: Panini.Batch.B092 | Panini.Derivation.WordAccent | same_words | A distinct semantic route can preserve both the full set of direct forms and the citation accent.
theorem same_words (d : Direct) (n : Count) :
    forms .reward .ins d n = forms .law .abl d n ∧
    forms .reward .abl d n = [] ∧ forms .law .ins d n = [] ∧
    forms .country .gen d n = forms .mantra .gen d n ∧
    accented .country .gen = accented .mantra .gen ∧
    (forms .country .gen d n = forms .forest .gen d n ↔ d = .acc ∧ n = .sg) := by
  refine ⟨(same_yat .reward .law rfl rfl (by decide) d n).mpr rfl, rfl, rfl,
    (same_yat .country .mantra rfl rfl (by decide) d n).mpr rfl, ?_, ?_⟩
  · rw [accent_eq, accent_eq]
    decide
  · apply (same_yat .country .forest rfl rfl (by decide) d n).trans
    cases d <;> cases n <;> decide

-- coverage: 4.4.89 | pledge | Only the debt and milking context yields the stipulated female name. The ṣ precedes ya and the direct inflection is feminine.
-- connects: Panini.Batch.B092 | Panini.Derivation.Feminine | pledge | The fixed name has the stem dhenuṣyā and feeds the full ā paradigm.
theorem pledge (creditor milk : Bool) (d : Direct) (n : Count) :
    (B092.suffixes (name .pledge) .citation (.given creditor milk) = [.yaWithSh] ↔
      creditor = true ∧ milk = true) ∧
    forms .pledge .citation d n = ["dhenuṣy" ++ Feminine.tail .tap d n] := by
  constructor
  · cases creditor <;> cases milk <;> decide
  · change (Feminine.inflect "dhenuṣy" .tap d n ++ []) = _
    rw [List.append_nil, Feminine.inflect_eq]

/-! ## Inference from a direct form with optional source case -/

structure Parse where
  reading : Reading
  affix : Suffix
  row : Direct
  count : Count
  deriving DecidableEq

def slots : List (Direct × Count) :=
  [(.nom,.sg),(.acc,.sg),(.nom,.du),(.acc,.du),(.nom,.pl),(.acc,.pl)]

def recover (pool : List Reading) (word : String) (clue : Option Case := none) : List Parse :=
  pool.flatMap fun r =>
    (choose r (clue.getD (source r))).flatMap fun a =>
      (slots.filter fun z => decide (word ∈ inflect (body r a) (site r).gender z.1 z.2)).map
        fun z => ⟨r,a,z.1,z.2⟩

theorem recover_iff (pool : List Reading) (word : String) (clue : Option Case)
    (r : Reading) (a : Suffix) (d : Direct) (n : Count) :
    Parse.mk r a d n ∈ recover pool word clue ↔
      r ∈ pool ∧ (clue = none ∨ clue = some (source r)) ∧ a ∈ available r ∧
        word ∈ inflect (body r a) (site r).gender d n := by
  have hslots : ∀ z, z ∈ slots := by rintro ⟨e,k⟩; cases e <;> cases k <;> decide
  have hclue : a ∈ choose r (clue.getD (source r)) ↔
      (clue = none ∨ clue = some (source r)) ∧ a ∈ available r := by
    cases clue with
    | none => simp [choose_eq]
    | some c => by_cases he : c = source r <;> simp [choose_eq,he]
  simp only [recover, List.mem_flatMap, List.mem_map, Prod.exists, List.mem_filter, hslots,
    true_and, decide_eq_true_eq, Parse.mk.injEq]
  constructor
  · rintro ⟨_,hr,_,ha,_,_,hw,rfl,rfl,rfl,rfl⟩
    exact ⟨hr,(hclue.mp ha).1,(hclue.mp ha).2,hw⟩
  · rintro ⟨hr,hc,ha,hw⟩
    exact ⟨r,hr,a,hclue.mpr ⟨hc,ha⟩,d,n,hw,rfl,rfl,rfl,rfl⟩

theorem round_trip (pool : List Reading) (word : String) (r : Reading)
    (c : Case) (d : Direct) (n : Count) :
    (∃ a, Parse.mk r a d n ∈ recover pool word (some c)) ↔ r ∈ pool ∧ word ∈ forms r c d n := by
  by_cases h : c = source r <;>
    simp [recover_iff, forms, choose_eq, h, List.mem_flatMap]


theorem direct_examples :
    forms .dust .nom .nom .pl = ["padyāḥ"] ∧
    forms .gravel .acc .nom .pl = ["padyāḥ"] ∧
    forms .crop .nom .nom .pl = ["mūlyāḥ"] ∧
    forms .pledge .citation .acc .sg = ["dhenuṣyām"] ∧
    forms .hearth .ins .nom .sg = ["gārhapatyaḥ"] ∧
    forms .river .ins .nom .sg = ["nāvyā"] ∧
    forms .law .abl .nom .sg = ["dharmyam"] ∧
    forms .justice .abl .nom .sg = ["nyāyyam"] ∧
    forms .will .ins .nom .sg = ["chandasyaḥ"] ∧
    forms .son .ins .nom .sg = ["aurasaḥ","urasyaḥ"] ∧
    forms .country .gen .nom .sg = ["hṛdyaḥ"] ∧
    forms .forest .gen .nom .sg = ["hṛdyam"] ∧
    forms .mantra .gen .nom .sg = ["hṛdyaḥ"] ∧
    forms (.till .three) .gen .nom .sg = ["trihalyaḥ"] := by
  decide +kernel

theorem recovery_examples :
    recover [.dust,.gravel] "padyāḥ" =
      [⟨.dust,.yat,.nom,.pl⟩,⟨.gravel,.yat,.nom,.pl⟩,⟨.gravel,.yat,.acc,.pl⟩] ∧
    recover [.dust,.gravel] "padyāḥ" (some .nom) = [⟨.dust,.yat,.nom,.pl⟩] ∧
    recover [.crop,.price,.cloth] "mūlyam" (some .ins) =
      [⟨.price,.yat,.nom,.sg⟩,⟨.price,.yat,.acc,.sg⟩,⟨.cloth,.yat,.acc,.sg⟩] ∧
    recover [.country,.forest,.mantra] "hṛdyaḥ" (some .gen) =
      [⟨.country,.yat,.nom,.sg⟩,⟨.mantra,.yat,.nom,.sg⟩] ∧
    recover [.son] "aurasaḥ" = [⟨.son,.aN,.nom,.sg⟩] ∧
    recover [.son] "urasyaḥ" = [⟨.son,.yat,.nom,.sg⟩] ∧
    recover [.son] "urasyaḥ" (some .gen) = [] := by
  decide +kernel


/-- The supported candidate pool, including each attested compound context. -/
def inventory : List Reading :=
  [.dust,.gravel,.crop,.pledge,.hearth,.water,.river,.friend,.reward,.poison,.price,.cloth,
   .field .none,.field .two,.field .three,.field .parama,.field .uttama,.comparable,
   .law,.path,.purpose,.justice,.will,.son,.country,.forest,.mantra,.making,.talk,
   .till .none,.till .two,.till .three,.escort]

theorem inventory_exact (r : Reading) : r ∈ inventory ↔ available r ≠ [] := by
  cases r with
  | field x | till x => cases x <;> decide
  | _ => decide

def analyze (word : String) (clue : Option Case := none) := recover inventory word clue

theorem analyze_iff (word : String) (clue : Option Case) (r : Reading)
    (a : Suffix) (d : Direct) (n : Count) :
    Parse.mk r a d n ∈ analyze word clue ↔
      (clue = none ∨ clue = some (source r)) ∧ a ∈ available r ∧
      word ∈ inflect (body r a) (site r).gender d n := by
  rw [analyze, recover_iff, inventory_exact]
  constructor
  · exact And.right
  · intro h
    exact ⟨List.ne_nil_of_mem h.2.1, h⟩

theorem exactly_one (b : String) (g : Gender) (d : Direct) (n : Count) :
    ∃ w, inflect b g d n = [w] := by
  apply List.length_eq_one_iff.mp
  cases g <;> cases d <;> simp [inflect, Feminine.inflect_eq, Paradigm.alternatives,
    Feminine.row]

/-- Every licensed choice is recoverable in each direct cell and no
other cell with the same row and number is added by the case clue. -/
theorem inverse_domain (clue : Option Case) (r : Reading) (a : Suffix)
    (d : Direct) (n : Count) :
    (∃ w, Parse.mk r a d n ∈ analyze w clue) ↔
      (clue = none ∨ clue = some (source r)) ∧ a ∈ available r := by
  obtain ⟨w,h⟩ := exactly_one (body r a) (site r).gender d n
  simp [analyze_iff,h]

theorem same_surface_iff (b : String) (g h : Gender) (d : Direct) (n : Count) :
    (∃ w ∈ inflect b g d n, w ∈ inflect b h d n) ↔
      coincidence g h d n = true := by
  obtain ⟨x,hx⟩ := exactly_one b g d n
  obtain ⟨y,hy⟩ := exactly_one b h d n
  rw [← coincident,hx,hy]
  simp

end Panini.Derivation.Qualities
