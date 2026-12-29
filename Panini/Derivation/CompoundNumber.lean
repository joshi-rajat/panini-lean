import Panini.Derivation.Agreement
import Panini.Batch.B109
import Panini.Batch.B118
import Panini.Batch.B119
import Panini.Batch.B164
import Panini.Batch.B138
import Panini.Batch.B139
import Panini.Batch.B140

/-!
# Recovering compound gender from endings, accent and renewed reference

In the ordinary tatpuruṣa fragment, the senses and membership of the two
stems in the construction are supplied. The first key is lexical. We
include a few attested junction spellings and otherwise assume simple
concatenation. For chāyā we use the short-vowel environment of kuḍya
and śalabha, with the internal c already supplied. The six feminine
heads have ordinary āp morphology. We compare the three non-address
nominatives after applying the compound gender rules. The accents are
local compound instructions, before inflection.

For short-a results we use Agreement's extension of the ordinary paradigm
to compound stems. The Vedic comparison varies the agreement decision
only. It does not enumerate special Vedic endings. The inverse theorems
concern spellings at pause for a fixed case and lexical base. They make
no claim about the intended interpretation of an unanalysed sentence.

Kāśikāvṛtti on 2.4.19 and 22–34, 5.3.5, 5.4.72, 74, 87–90,
6.2.86, 98 and 123, and 7.1.85–87. We follow B109 on the visible
a in 5.3.5 without deciding the disputed marker.
The earlier accent of chātri and its fellows takes precedence at 6.2.86.
See also 6.1.68, 87, 101, 104–105 and 7.1.18–20 for the nominatives.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
-/

namespace Panini.Derivation.CompoundNumber

open Batch Grammar Integration
open B063 (Count Case)

private theorem cancel (b x y : String) : b ++ x = b ++ y ↔ x = y := by
  constructor
  · intro h
    have hd := congrArg String.data h
    simp only [String.data_append] at hd
    exact congrArg String.mk (List.append_inj_right hd rfl)
  · rintro rfl
    rfl

/-! ## Final ā, the direct ending and the evidence of the dual -/

def apSup (n : Count) :=
  B160.rewriteSup .ordinary ⟨['ā'], .feminineAp, false⟩
    (.direct .nom (match n with | .sg => .sg | .du => .du | .pl => .pl))

theorem apSup_full (b : String) (n : Count) :
    apSup n = B160.rewriteSup .ordinary ⟨b.data ++ ['ā'], .feminineAp, false⟩
      (.direct .nom (match n with | .sg => .sg | .du => .du | .pl => .pl)) := by
  cases n with
  | sg | pl => rfl
  | du => exact (B160.apDualContrast .ordinary .nom (b.data ++ ['ā']) (by simp)).1.symm

/-- Feed only residual segments licensed for the indicated ending
into the ordinary long-ā nominative contacts. -/
def apJoin : B160.Ending → List String
  | .keep (.direct .nom .sg) =>
      if B126.endingResidue .aa .aap .su [.p .s] = [] then ["ā"] else []
  | .replace "śī" =>
      if B128.nominal .a .long .shi .fem .ordinary = [['A', 'I']]
      then B127.alternatives (.internal .long) (.plain .ii) else []
  | .keep (.direct .nom .pl) =>
      if B128.nominal .a .long .jas .fem .ordinary = [['A', 'a', 's']]
      then [String.mk ((B128.homogeneous [] .a .long .a .short ['s']).map
          fun c => if c = 'A' then 'ā' else c)] else []
  | _ => []

def apForms (base : String) (n : Count) :=
  (((apSup n).flatMap apJoin).flatMap Paradigm.pause).map (base ++ ·)

-- coverage: 6.1.68 | ap_eq | The ordinary long-ā nominative singular after loss of su contrasts with the dual and plural.
-- coverage: 7.1.18 | ap_eq | The āp nominative dual substitutes śī and joins by guṇa.
-- connects: Panini.Batch.B160 | Panini.Batch.B128 | ap_eq | The three nominative decisions route retained jas and substituted śī through distinct vowel contacts.
-- connects: Panini.Batch.B126 | Panini.Grammar.Paradigm | ap_eq | Apply su loss before the pause pass shared with the short-a forms.
theorem ap_eq (base : String) (n : Count) :
    apForms base n = [base ++ (match n with | .sg => "ā" | .du => "e" | .pl => "āḥ")] := by
  cases n <;> rfl

inductive Head where
  | sabha | sena | sura | chaya | shala | nisha
  deriving DecidableEq, Repr

def Head.key : Head → B028.Head
  | .sabha => .sabha | .sena => .sena | .sura => .sura
  | .chaya => .chaya | .shala => .shala | .nisha => .nisha

def Head.base (h : Head) (x : String) : String :=
  match h with
  | .sabha => (if x = "rājan" then "rāja" else if x = "rakṣas" then "rakṣaḥ" else x) ++ "sabh"
  | .sena => x ++ "sen"
  | .sura => x ++ "sur"
  | .chaya => x ++ "cchāy"
  | .shala => x ++ "śāl"
  | .nisha => (if x = "śvan" then "śva" else x) ++ "niś"

def finalVowel (b : String) (g : B028.Gender) :=
  B007.resolveFinal (.compound .simple .simple)
    (match g with | .neuter => .neuter | .fem => .feminine | .masc => .masculine)
    false .none (.femA b)

def nominative (b : String) (n : Count) (g : B028.Gender) : List String :=
  match finalVowel b g with
  | .longA => if g = .fem then apForms b n else []
  | .a => Paradigm.forms b .neuter .nom n
  | _ => []

def tat (k : B028.TatKind) (c : B028.Context) (h : Head) (n : Count) :=
  (B028.genders (.tat k c) h.key).map (fun g => (g, nominative (h.base c.first) n g))

private theorem nom_neuter (b : String) (n : Count) :
    nominative b n .neuter =
      [b ++ (match n with | .sg => "am" | .du => "e" | .pl => if Retroflex.nasalAfter b == 'R' then "āṇi" else "āni")] := by
  change Paradigm.forms b .neuter .nom n = _
  unfold Paradigm.forms
  cases h : (Retroflex.nasalAfter b == 'R') <;> cases n <;> rfl

-- coverage: 1.2.47 | dual_only | Neuter shortening changes the final stem vowel but the nominative dual still agrees in sound with that of feminine ā.
-- coverage: 7.1.19 | dual_only | The śī substitution in both nominative duals neutralizes the length contrast.
-- connects: Panini.Batch.B007 | Panini.Grammar.Paradigm | dual_only | Neutralization holds for either status of the nasal trigger in the neuter plural.
theorem dual_only (b : String) (n : Count) :
    finalVowel b .neuter = .a ∧ finalVowel b .fem = .longA ∧
    apSup .du = [B160.Ending.replace "śī"] ∧
    B160.rewriteSup .ordinary (Paradigm.nominal .neuter b.data) (.direct .nom .du) = apSup .du ∧
    (nominative b n .neuter = nominative b n .fem ↔ n = .du) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  change nominative b n .neuter = apForms b n ↔ _
  rw [nom_neuter, ap_eq, List.singleton_inj, cancel]
  cases h : (Retroflex.nasalAfter b == 'R') <;> cases n <;> decide


/-! ## The source of neuter agreement and the position of the accent -/

def hall (c : B028.Context) (n : Count) :=
  (tat .ordinary c .sabha n).map fun p =>
    (p.2, B139.assembly "sabhā" (if p.1 = .neuter then .prescribedNeuter else .other))

-- coverage: 2.4.23 | hall_eq | The four first members in the hall exception give neuter forms even outside the assembly reading.
-- coverage: 2.4.24 | hall_eq | The group sense of sabhā is sufficient with any first member.
-- coverage: 6.2.98 | hall_eq | Prescribed neuter gives final accent on the first member, unlike neuter from external agreement.
-- connects: Panini.Batch.B028 | Panini.Batch.B139 | hall_eq | Both the ending and the accent instruction are derived from the same sabhā reading.
theorem hall_eq (c : B028.Context) (n : Count) :
    let b := Head.sabha.base c.first
    hall c n = (if c.assembly ∨ c.first ∈ B028.hallKeys
      then [(Paradigm.forms b .neuter .nom n, .require .leftFinal)]
      else [(apForms b n, .pass)]) ∧
    B139.assembly "sabhā" .agreementNeuter = .pass := by
  refine ⟨?_, rfl⟩
  simp only [hall, tat, Head.key, B028.genders, B028.mandatory,
    Bool.or_eq_true, List.contains_iff_mem]
  split <;> rfl

/-- With an ordinary unlisted first member the sound of the dual
alone does not distinguish a meeting from a meeting hall. -/
theorem hall_contrast (x : String) (hx : x ∉ B028.hallKeys) (n : Count) :
    let a := hall {first := x, assembly := true} n
    let b := hall {first := x, assembly := false} n
    (a.map Prod.fst = b.map Prod.fst ↔ n = .du) ∧ a.map Prod.snd ≠ b.map Prod.snd := by
  simp only [(hall_eq _ _).1, hx, or_false, if_true, Bool.false_eq_true, if_false,
    List.map_cons, List.map_nil, List.cons.injEq, and_true]
  exact ⟨(dual_only _ n).2.2.2.2, by decide⟩

-- coverage: 2.4.19 | other_heads | Negative and karmadhāraya inputs retain feminine agreement for these heads.
-- coverage: 2.4.22 | other_heads | Abundant sources of chāyā force just the neuter in the ordinary construction.
-- coverage: 2.4.25 | other_heads | All five optional heads retain both analyses, including when the dual words coincide.
-- coverage: 2.4.26 | other_heads | Where the exception is inapplicable, the ordinary final ā member supplies feminine morphology.
-- connects: Panini.Batch.B028 | Panini.Grammar.Paradigm | other_heads | Exact ordered enumeration after gender choice, stem shortening and nominative inflection.
theorem other_heads (k : B028.TatKind) (c : B028.Context) (h : Head) (hh : h ≠ .sabha)
    (n : Count) :
    let b := h.base c.first
    let neut := (B028.Gender.neuter, Paradigm.forms b .neuter .nom n)
    let fem := (B028.Gender.fem, apForms b n)
    tat k c h n =
      if k ≠ .ordinary then [fem]
      else if h = .chaya ∧ c.manySources then [neut] else [neut, fem] := by
  cases k <;> cases h <;> first | contradiction | rfl | skip
  cases he : c.manySources <;> simp [tat, Head.key, B028.genders, B028.mandatory,
    B028.admitsOption, B028.Head.lexicalGender, he] <;> first | rfl | exact ⟨rfl, rfl⟩

/-- Paired spellings of the same lexical entries for the two accent
passes. The left inputs have separate vowel nuclei from the head. -/
inductive First where
  | chatri | aili | vyadi | brahmana | kshatriya | go
  deriving DecidableEq, Repr

def First.key : First → String
  | .chatri => "chātri" | .aili => "aili" | .vyadi => "vyāḍi"
  | .brahmana => "brāhmaṇa" | .kshatriya => "kṣatriya" | .go => "go"

def First.slp : First → String
  | .chatri => "CAtri" | .aili => "Eli" | .vyadi => "vyAqi"
  | .brahmana => "brAhmaRa" | .kshatriya => "kzatriya" | .go => "go"

/-- Zero-based compound position. Absent the two special rules we
use ordinary final accent. Śālā and śāla each have two nuclei. -/
def site (x : First) (g : B028.Gender) : Nat :=
  (B138.accent x.slp (.stem "SAlA")).getD
    ((B140.accent (.tat {neuterCompound := g == .neuter}) x.key "śālā").getD
      (B140.syllables x.key + 1))

def sheds (x : First) (n : Count) :=
  (tat .ordinary {first := x.key} .shala n).map fun p => (p.2, site x p.1)

-- coverage: 6.2.86 | shed_priority | For three sampled chātri terms left-initial accent overrides the competing right-initial rule even on the neuter reading.
-- coverage: 6.2.123 | shed_priority | With brāhmaṇa, kṣatriya and go the optional neuter has śā accented, the feminine ordinary final accent.
-- connects: Panini.Batch.B138 | Panini.Batch.B140 | shed_priority | Compare the winner with the independently active neuter rule in each of the six lexical environments.
theorem shed_priority (x : First) :
    let p := B140.syllables x.key
    B140.accent (.tat {neuterCompound := true}) x.key "śālā" = some p ∧
    B138.countV x.slp = p ∧
    (site x .neuter, site x .fem) =
      if x ∈ [.chatri, .aili, .vyadi] then (0, 0) else (p, p + 1) := by
  cases x <;> decide

-- connects: Panini.Batch.B028 | Panini.Batch.B138 | shed_ambiguity | The two śālā readings converge in both nominative spelling and accent precisely in the dual of the priority class.
theorem shed_ambiguity (x : First) (n : Count) :
    let b := Head.shala.base x.key
    let u := (nominative b n .neuter, site x .neuter)
    let v := (nominative b n .fem, site x .fem)
    sheds x n = [u, v] ∧ (u = v ↔ n = .du ∧ x ∈ [.chatri, .aili, .vyadi]) := by
  intro b u v
  have hs : site x .neuter = site x .fem ↔ x ∈ [.chatri, .aili, .vyadi] := by
    cases x <;> decide
  refine ⟨rfl, ?_⟩
  simp only [u, v, Prod.mk.injEq, (dual_only _ n).2.2.2.2, hs]

theorem long_controls :
    hall {first := "rājan"} .sg = [(["rājasabhā"], .pass)] ∧
    hall {first := "piśāca"} .sg = [(["piśācasabham"], .require .leftFinal)] ∧
    hall {first := "dāsī", assembly := true} .sg = [(["dāsīsabham"], .require .leftFinal)] ∧
    sheds .brahmana .du = [(["brāhmaṇaśāle"], 3), (["brāhmaṇaśāle"], 4)] ∧
    sheds .chatri .du = [(["chātriśāle"], 0), (["chātriśāle"], 0)] ∧
    (tat .ordinary {first := "kuḍya"} .chaya .sg).map Prod.snd =
      [["kuḍyacchāyam"], ["kuḍyacchāyā"]] ∧
    (tat .ordinary {first := "śalabha", manySources := true} .chaya .sg).map Prod.snd =
      [["śalabhacchāyam"]] ∧
    (tat .karmadharaya {first := "parama"} .sena .sg).map Prod.snd = [["paramasenā"]] := by
  decide


/-! ## What can be inferred when a short-a word is heard?

Fix the stem and the case. Compare every pause form, including both
choices in the ablative singular. Gender is audible in the nominative
and in the nonsingular accusative. -/

def diagnostic (c : Case) (n : Count) : Bool :=
  c == .nom || (c == .acc && n != .sg)

private theorem tail_test (g h : Paradigm.Gender) (c : Case) (n : Count) (live : Bool) :
    ∀ w ∈ Paradigm.tails g live c n,
      w ∈ Paradigm.tails h live c n ↔ (g = h ∨ diagnostic c n = false) := by
  cases c <;> cases n <;> cases g <;> cases h <;> cases live <;> decide

-- connects: Panini.Derivation.Agreement | Panini.Grammar.Paradigm | surface_iff | A generated word fixes number and determines gender exactly in the indicated five case-number slots.
theorem surface_iff {b w : String} {g : Paradigm.Gender} {c : Case} {n : Count}
    (hw : w ∈ Paradigm.forms b g c n) (h : Paradigm.Gender) (m : Count) :
    w ∈ Paradigm.forms b h c m ↔ n = m ∧ (g = h ∨ diagnostic c n = false) := by
  by_cases hn : n = m
  · subst m
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
    simp only [Paradigm.forms, List.mem_map, cancel, exists_eq_right, true_and]
    exact tail_test g h c n _ _ ht
  · exact iff_of_false (fun h' => hn (Agreement.fixed_case_number hw h'))
      (fun h' => hn h'.1)

inductive Pair where
  | horse | seasons | dayNight
  deriving DecidableEq, Repr

def Pair.left : Pair → B029.Left
  | .horse => .ashva | .seasons => .hemanta | .dayNight => .ahan

def Pair.right : Pair → B029.Right
  | .horse => .vadava | .seasons => .shishira | .dayNight => .ratra

def Pair.base : Pair → String
  | .horse => "aśvavaḍav" | .seasons => "hemantaśiśir" | .dayNight => "ahorātr"

def number : B029.CoordNumber → Count
  | .dual => .du | .plural => .pl

def supported : B029.Gender → Option Paradigm.Gender
  | .masc => some .masc | .neut => some .neuter | .fem => none

def pairGender (x : Pair) (r : B029.Register) (n : B029.CoordNumber) :=
  B029.compoundGender r (.coordinate n) x.left x.right

/-- All three determinations are masculine or neuter. -/
theorem supported_pair (x : Pair) (r : B029.Register) (n : B029.CoordNumber) :
    (supported (pairGender x r n)).isSome := by
  cases x <;> cases r <;> cases n <;> decide

def concord (x : Pair) (r : B029.Register) (n : B029.CoordNumber) :=
  (supported (pairGender x r n)).get (supported_pair x r n)

def coordinate (x : Pair) (r : B029.Register) (n : B029.CoordNumber) (c : Case) :=
  Agreement.inflect x.base c ⟨concord x r n, number n⟩

-- coverage: 2.4.27 | horse_branch | The dual and plural horse-mare reading has masculine agreement, while the collective preserves the neuter singular alternative.
-- connects: Panini.Batch.B029 | Panini.Derivation.Agreement | horse_branch | The complete list obtained for horse-mare decomposes into the collective and the independently inflected coordinate branch.
theorem horse_branch (n : B029.CoordNumber) (c : Case) :
    concord .horse .ordinary n = .masc ∧
    (Agreement.Dvandva.horseMare (n == .plural)).words c =
      Paradigm.forms Pair.horse.base .neuter c .sg ++
        (coordinate .horse .ordinary n c).words := by
  refine ⟨by cases n <;> rfl, ?_⟩
  unfold Agreement.Dvandva.words
  rw [(Agreement.Dvandva.choice_spec _).2]
  cases n <;> simp only [Agreement.Dvandva.policy, Agreement.spellings, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil] <;> rfl

-- coverage: 2.4.28 | register_inverse | Varying only register-conditioned agreement, noncollective hemanta-śiśira and ahan-rātra distinguish register exactly in the direct cases.
-- connects: Panini.Batch.B029 | Panini.Derivation.Agreement | register_inverse | On all three pairs a surface word fixes the coordinated number even across changes of register and gender.
theorem register_inverse (x : Pair) (r s : B029.Register) (m n : B029.CoordNumber)
    (c : Case) (w : String) (hw : w ∈ (coordinate x r m c).words) :
    w ∈ (coordinate x s n c).words ↔
      m = n ∧ (r = s ∨ x = .horse ∨ (c ≠ .nom ∧ c ≠ .acc)) := by
  change w ∈ Paradigm.forms x.base (concord x r m) c (number m) at hw
  rw [show (coordinate x s n c).words =
    Paradigm.forms x.base (concord x s n) c (number n) from rfl, surface_iff hw]
  have he : number m = number n ↔ m = n := by cases m <;> cases n <;> decide
  have hd : diagnostic c (number m) = false ↔ c ≠ .nom ∧ c ≠ .acc := by
    cases c <;> cases m <;> decide
  rw [he, hd]
  by_cases hm : m = n
  · subst n
    have hg : concord x r m = concord x s m ↔ r = s ∨ x = .horse := by
      cases x <;> cases r <;> cases s <;> cases m <;> decide
    rw [hg, or_assoc]
  · simp [hm]


/-! ## Derived heads and the two uses of negation

B119 supplies the right member, and we supply the attested first-member
junctions aho- and dvy-. In the numeral sample, two units as a group
and the derivative with taddhita-luk are distinct inputs. We inflect
the group in the singular. The other dvyahna example takes a supplied
masculine singular reading. -/

def nights (x : String) (r : B029.Register) (n : B029.CoordNumber) (c : Case) :=
  if B119.derive {first := x, construction := .dvandva} .ratri = some (.ac, "rātra")
  then some (coordinate .dayNight r n c) else none

-- coverage: 5.4.87 | nights_iff | Ahan is the only left input to the rātri dvandva that licenses the required ac in this model.
-- coverage: 2.4.28 | nights_iff | The same derived rātra head in the day-night pair gives masculine or neuter agreement according to register.
-- connects: Panini.Batch.B119 | Panini.Batch.B029 | nights_iff | The derived-head check gates actual day-night spellings under both concord regimes.
theorem nights_iff (x : String) (r : B029.Register) (n : B029.CoordNumber) (c : Case) :
    nights x r n c = if x = "ahan" then
        some (Agreement.inflect "ahorātr" c
          ⟨if r = .vedic then .neuter else .masc, number n⟩)
      else none := by
  have he : B119.derive {first := x, construction := .dvandva} .ratri = some (.ac, "rātra") ↔
      x = "ahan" := by
    rw [B119.night_extension]
    simp [B119.Construction.tat, B119.Construction.dvigu]
  simp only [nights, he]
  cases r <;> cases n <;> rfl

inductive Duration where
  | twoNights | twoDays | ofTwoDays
  deriving DecidableEq, Repr

def source (d : Duration) : B119.Frame :=
  if d = .ofTwoDays then
    {first := "dvi", construction := .derivativeDvigu, history := .taddhitaLuk}
  else {first := "dvi", construction := .collectiveDvigu}

def duration (d : Duration) (c : Case) : Option (B119.Affix × Agreement.Branch) := do
  let (f, right) ← B119.derive (source d) (if d = .twoNights then .ratri else .ahan)
  let (left, h) ← (match f, right with
    | .ac, "rātra" => some ("dvi", B029.Right.ratra)
    | .tac, "ahna" => some ("dvy", .ahna)
    | .tac, "aha" => some ("dvy", .aha)
    | _, _ => none)
  let b ← Retroflex.base? (left ++ right)
  let g ← supported (B029.compoundGender .ordinary .tatpurusha .other h)
  return (f, Agreement.inflect b c ⟨g, .sg⟩)

-- coverage: 2.4.29 | duration_eq | The three right stems actually derived with dvi all select masculine singular forms in the sampled readings.
-- coverage: 5.4.88 | duration_eq | Two-day derivative with secondary luk retains n in ahna before ṭac.
-- coverage: 5.4.89 | duration_eq | The two-day collective loses n with the same ṭac, in contrast with the rātri branch under ac.
-- connects: Panini.Batch.B119 | Panini.Derivation.Agreement | duration_eq | Parse the joined result of the selected affix before deriving all spellings for the requested case.
theorem duration_eq (d : Duration) (c : Case) :
    duration d c = some
      (if d = .twoNights then .ac else .tac,
       Agreement.inflect (match d with
         | .twoNights => "dvirātr" | .twoDays => "dvyah" | .ofTwoDays => "dvyahn")
         c ⟨.masc, .sg⟩) := by
  cases d <;> rfl

theorem time_controls :
    (nights "ahan" .ordinary .dual .nom).map Agreement.Branch.words = some ["ahorātrau"] ∧
    (nights "ahan" .vedic .dual .nom).map Agreement.Branch.words = some ["ahorātre"] ∧
    (nights "ahan" .vedic .plural .nom).map Agreement.Branch.words = some ["ahorātrāṇi"] ∧
    nights "dvi" .ordinary .dual .nom = none ∧
    (coordinate .seasons .ordinary .dual .nom).words = ["hemantaśiśire"] ∧
    (coordinate .seasons .vedic .dual .nom).words = ["hemantaśiśirau"] ∧
    (duration .twoNights .nom).map (·.2.words) = some ["dvirātraḥ"] ∧
    (duration .twoDays .nom).map (·.2.words) = some ["dvyahaḥ"] ∧
    (duration .ofTwoDays .nom).map (·.2.words) = some ["dvyahnaḥ"] := by decide

/-- The pathin head with no samāsānta still undergoes its own strong
stem treatment. The short and long a in pantha-ā then merge before s. -/
def unchangedPath : List String :=
  let out := B164.inStem B164.pathin ⟨.nom, .sg⟩
  if out.drop (out.length - 2) = ['a', 'A'] then
    let joined := B128.homogeneous (out.dropLast.dropLast) .a .short .a .long ['s']
    let iast := String.join (joined.map fun
      | 'T' => "th" | 'A' => "ā" | ch => String.singleton ch)
    Paradigm.pause ("a" ++ iast)
  else []

inductive Negative where
  | tat | external (g : B029.Gender)
  deriving DecidableEq, Repr

def path (r : Negative) :=
  let k := match r with | .tat => B118.Kind.tatpurusa .basic | .external _ => .bahuvrihi
  let c := match r with | .tat => B029.Construction.tatpurusha | .external g => .bahuvrihi g
  let g := B029.compoundGender .ordinary c .negation .patha
  (B118.choices ⟨"nañ", "pathin", k, .ordinary, .neutral⟩).flatMap fun
    | none => unchangedPath
    | some .a => match supported g with
      | some gender => Paradigm.forms "apath" gender .nom .sg
      | none => apForms "apath" .sg
    | _ => []

-- coverage: 2.4.30 | path_eq | Only the a-suffixed negative tatpuruṣa prescribes neuter. An external referent independently chooses agreement.
-- coverage: 5.4.72 | path_eq | Optional prohibition gives both apanthāḥ and apatham for the negative tatpuruṣa, while the bahuvrīhi has no bare pathin option.
-- connects: Panini.Batch.B118 | Panini.Batch.B164 | path_eq | The negative suffix prohibition leaves pathin available for its distinct strong-stem operation.
-- connects: Panini.Batch.B029 | Panini.Batch.B118 | path_eq | The same construction selects the final suffix menu and the scope of prescribed neuter.
theorem path_eq (r : Negative) :
    path r = match r with
      | .tat => ["apanthāḥ", "apatham"]
      | .external .masc => ["apathaḥ"]
      | .external .neut => ["apatham"]
      | .external .fem => ["apathā"] := by
  cases r with
  | tat => rfl
  | external g => cases g <;> rfl


/-! ## Lexical gender and a second predication

The antecedent is an analysed use of a noun with a matching demonstrative.
A hearing retains the spelling, case and number. The intended sense can be
tested against those data. Distinct predication indices represent genuinely
new assertions or instructions, as in B029. We do not read them off word
order. The idam pass below is confined to a compatible masculine analysis.
-/

def lexicalBase : B029.Lexeme → String
  | .ardharca => "ardharc"
  | .gomaya => "gomay"
  | .ambiguous .padma _ => "padm"
  | .ambiguous .shankha _ => "śaṅkh"

def variants (x : B029.Lexeme) (c : Case) (n : Count) :=
  ((B029.genders x).filterMap supported).map fun g =>
    Agreement.inflect (lexicalBase x) c ⟨g, n⟩

structure Heard where
  noun : B029.Lexeme
  form : String
  role : Case
  count : Count
  deriving DecidableEq, Repr

def analyses (s : Heard) : List Paradigm.Gender :=
  ((variants s.noun s.role s.count).filter fun b => b.words.contains s.form).map
    (fun b => b.features.gender)

def treasure : B029.Lexeme → Bool
  | .ambiguous _ .treasure => true
  | _ => false

-- coverage: 2.4.31 | analyses_iff | Exactly the compatible forms of the masculine paradigm and, outside the two treasure readings, the neuter paradigm survive.
-- connects: Panini.Batch.B029 | Panini.Derivation.Agreement | analyses_iff | Filter actual inflected branches by the heard form before inspecting their lexical gender.
theorem analyses_iff (s : Heard) (g : Paradigm.Gender) :
    g ∈ analyses s ↔
      (g = .masc ∨ treasure s.noun = false) ∧
      s.form ∈ Paradigm.forms (lexicalBase s.noun) g s.role s.count := by
  have hg : g ∈ (B029.genders s.noun).filterMap supported ↔
      g = .masc ∨ treasure s.noun = false := by
    cases s.noun with
    | ambiguous x r => cases x <;> cases r <;> cases g <;> decide
    | _ => cases g <;> decide
  rw [← hg]
  unfold analyses variants
  rw [List.mem_map]
  constructor
  · rintro ⟨b, hb, he⟩
    obtain ⟨ha, hw⟩ := List.mem_filter.mp hb
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    change t = g at he
    subst t
    exact ⟨ht, List.contains_iff_mem.mp hw⟩
  · rintro ⟨ht, hw⟩
    exact ⟨Agreement.inflect _ _ ⟨g, _⟩, List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨g, ht, rfl⟩, List.contains_iff_mem.mpr hw⟩, rfl⟩

-- coverage: 2.4.31 | lexical_ambiguity | Even an aquatic reading permits both gender analyses of one word only in the nondiagnostic cells.
theorem lexical_ambiguity (s : Heard) (h : Paradigm.Gender.masc ∈ analyses s) :
    Paradigm.Gender.neuter ∈ analyses s ↔
      treasure s.noun = false ∧ diagnostic s.role s.count = false := by
  rw [analyses_iff] at h ⊢
  simp [surface_iff h.2]

def column : Count → B029.Number
  | .sg => .sg | .du => .du | .pl => .pl

def row : Case → B029.Case
  | .nom => .nom | .acc => .acc | .instr => .ins | .dat => .dat
  | .abl => .abl | .gen => .gen | .loc => .loc

def renewed (s : Heard) (prev now : B029.Mention) (c : Case) :=
  if .masc ∈ analyses s then
    B029.anaphora (some prev) now .idam (.sup (row c) (column s.count))
  else none

-- coverage: 2.4.32 | renewed_iff | Repeated idam in a masculine continuation keeps the antecedent number and takes low a from the third case onward except ena slots.
-- coverage: 2.4.34 | renewed_iff | The same antecedent licenses low ena instead for accusative, instrumental singular and genitive or locative dual.
-- connects: Panini.Batch.B029 | Panini.Grammar.Paradigm | renewed_iff | A word compatible with the masculine paradigm is necessary even when another reading gives the identical spelling.
theorem renewed_iff (s : Heard) (prev now : B029.Mention) (c : Case) :
    let valid := s.form ∈ Paradigm.forms (lexicalBase s.noun) .masc s.role s.count ∧
      prev.refId = now.refId ∧ prev.predId ≠ now.predId
    let exceptional := c = .instr ∧ s.count = .sg ∨ (c = .gen ∨ c = .loc) ∧ s.count = .du
    (renewed s prev now c = some ⟨"a", .anudatta, .unchanged⟩ ↔
      valid ∧ 3 ≤ (row c).index ∧ ¬exceptional) ∧
    (renewed s prev now c = some ⟨"ena", .anudatta, .unchanged⟩ ↔
      valid ∧ (c = .acc ∨ exceptional)) := by
  intro valid exceptional
  have he : (row c = .ins ∧ column s.count = .sg ∨
      (row c = .gen ∨ row c = .loc) ∧ column s.count = .du) ↔ exceptional := by
    unfold exceptional
    cases c <;> cases s.count <;> decide
  have ha : row c = .acc ↔ c = .acc := by cases c <;> decide
  simp [renewed, analyses_iff, B029.idamOblique, B029.enaSlots, valid, he, ha, and_assoc]

/-- Realization for the ena slots, idam's dative, genitive, locative
and ablative singular, and the three oblique bhyām duals. Other
recognized changes are still available in renewed. -/
def idamForms (s : Heard) (prev now : B029.Mention) (c : Case) : List String :=
  match renewed s prev now c with
  | none => []
  | some q =>
    if q.base = "ena" then Paradigm.forms "en" .masc c s.count
    else match s.count, NumberCase.coordinate c s.count with
      | .sg, some ending =>
        (B160.rewriteSup .ordinary ⟨q.base.data, .deictic .idam false, false⟩ ending).flatMap
          (fun e => Paradigm.pause (q.base ++ e.spelling))
      | .du, none => Paradigm.forms "" .masc c .du
      | _, _ => []

-- connects: Panini.Batch.B029 | Panini.Batch.B160 | dative | Repeated short a in a compatible singular analysis takes the pronominal smai ending.
theorem dative (s : Heard) (prev now : B029.Mention) (hs : s.count = .sg) :
    idamForms s prev now .dat =
      if .masc ∈ analyses s ∧ prev.refId = now.refId ∧ prev.predId ≠ now.predId
      then ["asmai"] else [] := by
  unfold idamForms renewed
  rw [hs]
  by_cases h : Paradigm.Gender.masc ∈ analyses s
  · rw [if_pos h, B029.anaphora]
    by_cases hr : prev.refId = now.refId ∧ prev.predId ≠ now.predId
    · rw [if_pos hr, if_pos ⟨h, hr⟩]; rfl
    · simp [hr]
  · simp [h]


/-- The same spatial or source relation recurs in the second assertion.
The taddhita affix is selected by 5.3. The repeated-reference pass
checks its actual base against the independently licensed stem and
reports both pitch instructions. No assignment here leaves ordinary
non-repeated uses open. -/
def adverb (s : Heard) (prev now : B029.Mention) :
    List (String × B029.Accent × B029.Accent) :=
  if analyses s = [] then []
  else
    let affixes := match s.role with
      | .abl => B109.choose .etad .ablative
      | .loc => B109.choose .etad (.place .ordinary)
      | _ => []
    affixes.flatMap fun affix =>
      let endings := match affix with
        | .tral => [B029.Ending.tra]
        | .tasil => [.tas]
        | _ => []
      endings.flatMap fun e =>
        (B029.anaphora (some prev) now .etad e).toList.flatMap fun a =>
          if a.base ∈ B109.stems .etad affix then
            [(B109.joinForm affix a.base, a.stemAccent, a.suffixAccent)]
          else []

-- coverage: 2.4.33 | adverb_eq | On renewed reference the same locative or ablative relation gives a low stem and a low suffix in atra or ataḥ.
-- coverage: 5.3.5 | adverb_eq | The visible a of etad after renewed reference matches the stem licensed for each of the two prāgdiśīya affixes.
-- connects: Panini.Batch.B029 | Panini.Batch.B109 | adverb_eq | A licensed antecedent and separate assertion gate both the actual adverbial spelling and the low pitch instructions.
theorem adverb_eq (s : Heard) (prev now : B029.Mention) :
    adverb s prev now =
      if analyses s ≠ [] ∧ prev.refId = now.refId ∧ prev.predId ≠ now.predId then
        match s.role with
        | .loc => [("atra", .anudatta, .anudatta)]
        | .abl => [("ataḥ", .anudatta, .anudatta)]
        | _ => []
      else [] := by
  unfold adverb
  by_cases h : analyses s = []
  · simp [h]
  simp only [h, if_false, ne_eq, not_false_eq_true, true_and]
  by_cases hr : prev.refId = now.refId ∧ prev.predId ≠ now.predId
  · rw [if_pos hr]
    cases s.role <;> first | rfl | simp only [B029.anaphora, if_pos hr] <;> rfl
  · rw [if_neg hr]
    cases s.role <;> first | rfl | simp only [B029.anaphora, if_neg hr] <;> rfl

theorem renewed_controls :
    let p : B029.Mention := ⟨3, 1⟩
    let q : B029.Mention := ⟨3, 2⟩
    let x : Heard := ⟨.ambiguous .padma .aquatic, "padmam", .acc, .sg⟩
    let y : Heard := ⟨.ambiguous .padma .aquatic, "padmau", .nom, .du⟩
    let z : Heard := ⟨.ambiguous .padma .aquatic, "padme", .loc, .sg⟩
    analyses x = [.masc, .neuter] ∧
    analyses {x with noun := .ambiguous .padma .treasure} = [.masc] ∧
    analyses {x with role := .nom} = [.neuter] ∧
    analyses {x with noun := .ambiguous .padma .treasure, role := .nom} = [] ∧
    idamForms x p q .dat = ["asmai"] ∧
    idamForms {x with role := .nom} p q .dat = [] ∧
    idamForms x p q .instr = ["enena"] ∧
    idamForms y p q .instr = ["ābhyām"] ∧
    idamForms y p q .gen = ["enayoḥ"] ∧
    idamForms y p p .instr = [] ∧
    adverb z p q = [("atra", .anudatta, .anudatta)] ∧
    adverb {z with form := "padmāt", role := .abl} p q = [("ataḥ", .anudatta, .anudatta)] ∧
    adverb z p p = [] ∧ adverb z p ⟨4, 2⟩ = [] := by decide

end Panini.Derivation.CompoundNumber
