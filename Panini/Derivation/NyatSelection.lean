import Panini.Derivation.Krtya
import Panini.Grammar.Phonemes
import Panini.Grammar.Paradigm
import Panini.Batch.B081
import Panini.Batch.B174
import Panini.Batch.B175

/-!
# Which ya derivative, and what reveals its reading?

This compares the yat and ṇyat routes, adding the specific kyap
alternatives and lexical readings indicated below. Competing suffixes
with other residues and lexical exceptions outside those indicated
are not enumerated. The root is a supplied lexical analysis after
marker removal. In particular the formal laws on arbitrary final
sounds concern *local* proposals and ordinary grade, without claims
of lexical existence or of priority over unmodeled provisions.

The first section uses SLP1 (f/F = ṛ/ṝ, u/U = u/ū, O = au, A = ā).
Its left context is copied without external sandhi. In later sections
surface results are unaccented IAST. The sense, register, prefix and
any required companion are separate inputs. Empty output rejects only
the selected analysis. The existing analysis of √as is outside this scope.

Principal sources are the Kāśikā on 3.1.120–130 and 7.3.52, 65–69.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.125.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.126.htm
-/

namespace Panini.Derivation.NyatSelection

open Batch Integration Grammar

/-! ## The two lengths of u

Start with yat from the vowel ending. Compare the candidate with
B038's choice before calculating any grade. Use the marker actually
read by Krtya from the ṇyat citation. Yat instead gives regular guṇa.
The two resulting vowels meet the very y that conditioned the grade.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.79.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.80.htm
-/

inductive U where
  | short | long
  deriving DecidableEq, Repr

def U.code : U → Char
  | .short => 'u' | .long => 'U'

def uRoot (xs : List Char) (v : U) := String.mk (xs ++ [v.code])

def pre (p : String) : List B036.Sounds := if p = "" then [] else [p.toList]

def menu (p : String) (xs : List Char) (v : U) (needed : Bool) : List B036.Affix :=
  let b := B036.Base.dhatu (xs ++ [v.code])
  if .yat ∈ B036.proposals b (pre p) then
    match B038.yaChoice p (uRoot xs v) needed with
    | some .nyat => B036.compete b false .yat .nyat
    | some .yat => [.yat]
    | _ => []
  else []

def strong (p : String) (xs : List Char) (v : U) (needed : Bool) :=
  B038.exceptionalYa p (uRoot xs v) || needed

theorem u_choice (p : String) (xs : List Char) (v : U) (needed : Bool) :
    B038.yaChoice p (uRoot xs v) needed =
      some (if strong p xs v needed then .nyat else .yat) := by
  rw [B038.yaChoice, strong]
  cases e : B038.exceptionalYa p (uRoot xs v) with
  | true => rfl
  | false =>
    cases v <;> cases needed <;> simp [uRoot,U.code] <;> rfl

-- coverage: 3.1.97 | menu_exact | Both lengths of u initially propose yat, with no loss of the proposal even when a later rule defeats it.
-- coverage: 3.1.125 | menu_exact | Outside the exceptional list, necessity replaces the earlier yat with ṇyat rather than adding a second option.
-- connects: Panini.Batch.B036 | Panini.Batch.B038 | menu_exact | Actual same-residue competition selects exactly one technical affix according to necessity and the exceptional predicate.
theorem menu_exact (p : String) (xs : List Char) (v : U) (needed : Bool) :
    menu p xs v needed = [if strong p xs v needed then .nyat else .yat] := by
  have h := B036.vowel_yat xs v.code (by cases v <;> decide) (pre p)
  simp only [menu, if_pos h, u_choice]
  cases strong p xs v needed <;> rfl

def yat : B175.Affix := { kind := .ardha, first := 'y', rest := ['a'] }

def uGrade (v : U) : B036.Affix → List Char
  | .yat => B175.regular [v.code] .simple yat
  | .nyat => B170.strengthen (.ordinary (Krtya.gradeMarker .nyat)) [v.code]
  | _ => []

def spelling (xs : B126.Form) := String.mk (xs.map (Strong.slp ∘ Krtya.standard))

def tail (v : U) (a : B036.Affix) (cause following : Nat) : List String :=
  let ctx : B126.Contact := ⟨.internal,.root (some cause),some following⟩
  let finish := fun x => (B126.junction true ctx [] (.p x) (.p .y) [.p .a]).map spelling
  match uGrade v a with
  | ['o'] => finish .o
  | ['O'] => finish .au
  | _ => []

-- coverage: 6.1.79 | vanta | Guṇa o gives av and vṛddhi au gives āv before y of the suffix in the matching root context.
-- coverage: 6.1.80 | vanta | A different suffix occurrence leaves a control with o or au before y. The two occurrence identifiers must coincide.
-- connects: Panini.Batch.B175 | Panini.Batch.B126 | vanta | Feed guṇa of the same u or ū into the conditioned root junction.
-- connects: Panini.Batch.B170 | Panini.Batch.B126 | vanta | The ṇ marker changes the input grade, with the same check of the identity of the following affix.
theorem vanta (v : U) (i j : Nat) :
    tail v .yat i j = [if i = j then "avya" else "oya"] ∧
    tail v .nyat i j = [if i = j then "Avya" else "Oya"] := by
  cases v <;> by_cases eq : i = j <;>
    simp [tail, uGrade, U.code, B126.junction, B126.beforeY, B126.Contact.affixMatches,
      eq, B126.ecExpansion, B126.Phone.radical] <;> exact ⟨rfl,rfl⟩

def uForms (p : String) (xs : List Char) (v : U) (needed : Bool) (i : Nat) :=
  (menu p xs v needed).flatMap fun a =>
    (tail v a i i).map fun t => p ++ (String.mk xs ++ t)

theorem u_surface (p : String) (xs : List Char) (v : U) (n : Bool) (i : Nat) :
    uForms p xs v n i =
      [p ++ (String.mk xs ++ if strong p xs v n then "Avya" else "avya")] := by
  rw [uForms, menu_exact]
  cases strong p xs v n <;> simp [(vanta v i i).1, (vanta v i i).2]

-- connects: Panini.Batch.B038 | Panini.Batch.B126 | u_agreement | The short direct model and the independent grade and same-affix junction give identical SLP1 stems on every u and ū input.
theorem u_agreement (p : String) (xs : List Char) (v : U) (n : Bool) (i : Nat) :
    uForms p xs v n i = (B038.yaStem p (uRoot xs v) n).toList := by
  rw [u_surface, B038.yaStem, u_choice]
  cases strong p xs v n <;> cases v <;>
    simp [B038.yaBase, uRoot, U.code, B038.noFinal, String.append_assoc]

-- coverage: 3.1.125 | u_inverse | For fixed input outside the overrides, the spelling recovers necessity even when the affix occurrence index is forgotten.
theorem u_inverse (p : String) (xs : List Char) (v : U) (n m : Bool) (i j : Nat) :
    uForms p xs v n i = uForms p xs v m j ↔
      B038.exceptionalYa p (uRoot xs v) = true ∨ n = m := by
  have diff : p ++ (String.mk xs ++ "avya") ≠ p ++ (String.mk xs ++ "Avya") := by
    intro h
    have e := congrArg String.data h
    simp only [String.data_append] at e
    exact (by decide : "avya".data ≠ "Avya".data)
      (List.append_cancel_left (List.append_cancel_left e))
  simp only [u_surface,strong]
  by_cases h : B038.exceptionalYa p (uRoot xs v) = true <;> cases n <;> cases m <;>
    simp [h,diff, Ne.symm diff]

def uIAST (p : String) (xs : List Char) (v : U) (n : Bool) :=
  (uForms p xs v n 0).filterMap Phonemes.slpToIAST?

-- coverage: 3.1.126 | vowel_exceptions | The two u-class exceptions use ṇyat even without necessity. Bare su lacks the ā condition.
theorem vowel_exceptions (n : Bool) :
    uIAST "" ['l'] .long n = (if n then ["lāvya"] else ["lavya"]) ∧
    uIAST "" ['p'] .long n = (if n then ["pāvya"] else ["pavya"]) ∧
    uIAST "" ['s'] .short n = (if n then ["sāvya"] else ["savya"]) ∧
    uIAST "A" ['s'] .short n = ["āsāvya"] ∧
    uIAST "" ['y'] .short n = ["yāvya"] := by
  cases n <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-! ## Final ṛ and ṝ, then the labial controls

The ṛ comparison is local to yat versus ṇyat. A separate kyap
candidate can still exist, as for kṛ below. For the consonants
we distinguish a *provisional* preference for yat after a short a
and a labial from the later lexical override.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.98.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
-/

def marked (xs : List Char) (a : B037.Affix) :=
  B170.strengthen (.ordinary (Krtya.gradeMarker a)) xs

-- coverage: 3.1.124 | r_vowel | Both ṛ vowels, unlike ordinary u, always displace provisional yat by ṇyat in this comparison.
-- coverage: 7.2.115 | r_vowel | The recovered ṇ marker produces ār at either vocalic ṛ ending, agreeing with the complete local stem.
-- connects: Panini.Batch.B036 | Panini.Batch.B038 | r_vowel | Initial vowel proposal and competing affix agree on the same unmodified root string.
-- connects: Panini.Derivation.Krtya | Panini.Batch.B170 | r_vowel | The marker read from the suffix citation determines grade on a root with arbitrary left context.
theorem r_vowel (xs : List Char) (c : Char) (hc : c = 'f' ∨ c = 'F')
    (p : String) (n : Bool) :
    let r := String.mk (xs ++ [c])
    .yat ∈ B036.proposals (.dhatu (xs ++ [c])) (pre p) ∧
    B038.yaChoice p r n = some .nyat ∧
    marked (xs ++ [c]) .nyat = xs ++ ['A','r'] ∧
    B038.yaStem p r n = some (p ++ String.mk (marked (xs ++ [c]) .nyat) ++ "ya") := by
  have aff := B038.rFinal_nyat p xs c n hc
  have grade : marked (xs ++ [c]) .nyat = xs ++ ['A','r'] := by
    rcases hc with rfl | rfl <;>
      exact B170.marked_final xs _ .nit (.inr rfl) (by decide)
  refine ⟨B036.vowel_yat _ _ (by rcases hc with rfl | rfl <;> decide) _,aff,grade,?_⟩
  rw [B038.yaStem, aff, grade]
  have sh : String.mk (xs ++ ['A','r']) = String.mk xs ++ "Ar" := rfl
  rw [sh]
  rcases hc with rfl | rfl <;> simp [B038.yaBase, B038.noFinal, String.append_assoc]

def labial (p r : String) (n : Bool) : List String :=
  let early := B036.againstNyat r.toList (pre p)
  let chosen := if B038.exceptionalYa p r then
      B036.compete (.dhatu r.toList) false .yat .nyat else early
  chosen.filterMap fun a => do
    let k ← Krtya.asYa a
    if B038.yaChoice p r n = some (if k = .nyat then .nyat else .yat) then
      Phonemes.slpToIAST? (p ++ String.mk (marked r.toList k) ++ "ya")
    else none

-- coverage: 7.2.116 | labial_grade | Only ṇyat in the two-affix comparison lengthens short penultimate a before the final labial.
-- connects: Panini.Batch.B036 | Panini.Batch.B170 | labial_grade | Ordinary labial eligibility and the two different marker-conditioned grades are computed on the very same sounds.
theorem labial_grade (xs : List Char) (c : Char) (hc : c ∈ B036.pu)
    (hne : xs ++ ['a',c] ≠ "yam".toList) (ps : List B036.Sounds) :
    B036.againstNyat (xs ++ ['a',c]) ps = [.yat] ∧
    marked (xs ++ ['a',c]) .yat = xs ++ ['a',c] ∧
    marked (xs ++ ['a',c]) .nyat = xs ++ ['A',c] := by
  refine ⟨B036.labial_blocks_nyat _ _ hc hne ps,rfl,
    B170.marked_penultimate xs c .nit (.inr rfl) ?_⟩
  simp [B036.pu] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide

-- coverage: 3.1.98 | labial_overrides | Śap and labh retain short a before yat in contrast to the five labial exceptions.
-- coverage: 3.1.126 | labial_overrides | Five exceptional labial stems override the competing yat. Their choice is independent of necessity.
-- connects: Panini.Batch.B036 | Panini.Batch.B038 | labial_overrides | Resolve the later lexical override and validate it against the short productive decision on each input.
theorem labial_overrides (n : Bool) :
    ["Sap","laB","vap","rap","lap","trap"].map (fun r => labial "" r n) =
      [["śapya"],["labhya"],["vāpya"],["rāpya"],["lāpya"],["trāpya"]] ∧
    labial "A" "cam" n = ["ācāmya"] := by
  cases n <;> exact ⟨rfl,rfl⟩

/-! ## Palatals and competing interpretations

The consonant rule licenses ṇyat. Do not generally use B038.yaBase
to finish a c- or j-final root. The same necessity reading must be
passed on to the stop rule. Here the two separate spellings in a
CJ entry supply the same sounds, as checked below. The particular
sense also matters in the vac, yuj and bhuj examples.
-/

inductive CJ where
  | pac | vac | yaj | ruc | yuj | bhuj
  deriving DecidableEq, Repr

def CJ.raw : CJ → String
  | .pac => "pac" | .vac => "vac" | .yaj => "yaj"
  | .ruc => "ruc" | .yuj => "yuj" | .bhuj => "Buj"

def CJ.shape : CJ → B174.CJRoot
  | .pac => ⟨"p",'a',.c⟩ | .vac => ⟨"v",'a',.c⟩ | .yaj => ⟨"y",'a',.j⟩
  | .ruc => ⟨"r",'u',.c⟩ | .yuj => ⟨"y",'u',.j⟩ | .bhuj => ⟨"bh",'u',.j⟩

def palatal (x : CJ) (p : String) (s : B174.Sense) : List String :=
  match B038.yaChoice p x.raw (s == .necessity) with
  | some .nyat => [B174.nyat x.shape p s]
  | _ => []

-- coverage: 3.1.124 | palatal_affix | The six palatal-final roots first license ṇyat, regardless of whether their palatal survives later.
-- connects: Panini.Batch.B038 | Panini.Batch.B174 | palatal_affix | The same input root in each encoding feeds the affix decision and the later consonant operation.
theorem palatal_affix (x : CJ) (p : String) (s : B174.Sense) :
    Phonemes.slpToIAST? x.raw = some x.shape.spelling ∧
    B038.yaChoice p x.raw (s == .necessity) = some .nyat ∧
    palatal x p s = [B174.nyat x.shape p s] := by
  have h : B038.yaChoice p x.raw (s == .necessity) = some .nyat := by
    unfold B038.yaChoice B038.exceptionalYa
    cases p == "A" <;> cases x <;> cases s <;> rfl
  exact ⟨by cases x <;> rfl,h,by rw [palatal, h]⟩

-- coverage: 7.3.52 | two_pac | Ordinary pac at ṇyat has k.
-- coverage: 7.3.65 | two_pac | Necessity retains c with unchanged ṇyat. B038's short spelling model cannot preserve this distinction.
-- connects: Panini.Batch.B038 | Panini.Batch.B174 | two_pac | Recover precisely the condition under which the shorter c-final spelling model agrees with the contextual model for pac.
theorem two_pac (n : Bool) :
    let answer := palatal .pac "" (if n then .necessity else .ordinary)
    let direct := (B038.yaStem "" "pac" n).bind Phonemes.slpToIAST?
    answer = [if n then "pācya" else "pākya"] ∧
    (direct.toList = answer ↔ n = false) := by
  cases n <;> decide

-- coverage: 7.3.66 | stop_controls | Yaj and ruc are lexical controls where a palatal can already survive without necessity.
-- coverage: 7.3.67 | stop_controls | Vac in ordinary use differs from the linguistic name.
-- coverage: 7.3.68 | stop_controls | Pra and ni with yuj in possibility readings retain j while the ordinary pra reading gives g.
-- coverage: 7.3.69 | stop_controls | Bhuj distinguishes the food reading from ordinary use under the same ṇyat.
theorem stop_controls :
    palatal .yaj "" .ordinary = ["yājya"] ∧ palatal .ruc "" .ordinary = ["rocya"] ∧
    palatal .vac "" .ordinary = ["vācya"] ∧ palatal .vac "" .linguisticName = ["vākya"] ∧
    palatal .yuj "pra" .possible = ["prayojya"] ∧
    palatal .yuj "ni" .possible = ["niyojya"] ∧ palatal .yuj "pra" .ordinary = ["prayogya"] ∧
    palatal .bhuj "" .food = ["bhojya"] ∧ palatal .bhuj "" .ordinary = ["bhogya"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def citation (g : Paradigm.Gender) (forms : List String) : List String :=
  forms.flatMap fun w => (Paradigm.derive? w g .nom 1).getD []

def optional (r : B037.RRoot) :=
  (Krtya.derive (Krtya.base r) r "").map Prod.snd

-- coverage: 3.1.120 | opposite_defaults | Retain both kyap and ṇyat options for kṛ and vṛṣ through neuter nominative singular inflection.
-- connects: Panini.Derivation.Krtya | Panini.Grammar.Paradigm | opposite_defaults | Inflect the outputs obtained after actual suffix competition and marker processing.
theorem opposite_defaults :
    citation .neuter (optional .kr) = ["kṛtyam","kāryam"] ∧
    citation .neuter (optional .vrs) = ["vṛṣyam","varṣyam"] := by
  exact ⟨rfl,rfl⟩

def yuj (u : B037.YujUse) :=
  match (B037.yujStem u).1 with
  | .nyat => palatal .yuj "" .ordinary
  | .kyap => [(B037.yujStem u).2]
  | _ => []

-- coverage: 3.1.121 | transport | Yuj has special kyap for transport. Ordinary suitability takes ṇyat with a different vowel but the same velar.
-- connects: Panini.Batch.B037 | Panini.Batch.B174 | transport | The special lexical comparison and the palatal rule agree on the ordinary ṇyat form.
-- connects: Panini.Batch.B037 | Panini.Grammar.Paradigm | transport | The two masculine adjectives remain distinguishable after singular inflection.
theorem transport (u : B037.YujUse) :
    yuj u = [(B037.yujStem u).2] ∧
    citation .masc (yuj u) = [if u = .meansOfTransport then "yugyaḥ" else "yogyaḥ"] := by
  cases u <;> exact ⟨rfl,rfl⟩

/-! ## Inverting necessity

A fixed lexical analysis and the observed neuter nominative singular
are given. We consider two inputs differing only in necessity. For
palatals the non-necessity reading is ordinary, excluding the further
name, possibility and food distinctions. Preserve the kyap alternatives
of 3.1.120 in both local queries. Do not include an outer avaśya
compound or infer syntactic necessity from form alone outside this model.
-/

inductive Key where
  | lu | pu | su | aSu | yu | hr | kr | vrs | vap | pal (x : CJ)
  deriving DecidableEq, Repr

def answers (k : Key) (n : Bool) :=
  citation .neuter <| match k with
  | .lu => uIAST "" ['l'] .long n
  | .pu => uIAST "" ['p'] .long n
  | .su => uIAST "" ['s'] .short n
  | .aSu => uIAST "A" ['s'] .short n
  | .yu => uIAST "" ['y'] .short n
  | .hr => ((B038.yaStem "" "hf" n).bind Phonemes.slpToIAST?).toList
  | .kr => optional .kr
  | .vrs => optional .vrs
  | .vap => labial "" "vap" n
  | .pal x => palatal x "" (if n then .necessity else .ordinary)

def visible : Key → Bool
  | .lu | .pu | .su | .pal .pac | .pal .yuj | .pal .bhuj => true
  | _ => false

theorem answers_check (k : Key) :
    (answers k false == answers k true) = !visible k ∧
    (answers k false).any (answers k true).contains = !visible k ∧
    (answers k false).isEmpty = false ∧ (answers k true).isEmpty = false := by
  cases k with
  | pal x => cases x <;> exact ⟨rfl,rfl,rfl,rfl⟩
  | _ => exact ⟨rfl,rfl,rfl,rfl⟩

def recover (k : Key) (word : String) :=
  [false,true].filter fun n => (answers k n).contains word

-- connects: Panini.Batch.B174 | Panini.Grammar.Paradigm | recovery | Determine whether the inflected spelling recovers necessity, including both palatal changes and the u-vowel contrast.
-- connects: Panini.Derivation.Krtya | Panini.Grammar.Phonemes | recovery | Invert over the same spelling domain for readings with multiple ya options and readings obtained from the SLP1 grade calculation.
theorem recovery (k : Key) (word : String) (n : Bool) (h : word ∈ answers k n) :
    recover k word = (if visible k then [n] else [false,true]) := by
  obtain ⟨same,common,_,_⟩ := answers_check k
  cases vis : visible k with
  | false =>
    simp [vis] at same
    cases n with
    | false => rw [same] at h; simp [recover, same, h]
    | true => simp [recover,same,h]
  | true =>
    have apart : ∀ w ∈ answers k false, w ∉ answers k true := by
      simpa [vis] using common
    cases n with
    | false => simp [recover, h, apart word h]
    | true =>
      have absent : word ∉ answers k false := fun hm => apart word hm h
      simp [recover, h, absent]

theorem recovery_controls :
    recover .lu "lāvyam" = [true] ∧ recover .lu "lavyam" = [false] ∧
    recover (.pal .pac) "pācyam" = [true] ∧ recover (.pal .pac) "pākyam" = [false] ∧
    recover .aSu "āsāvyam" = [false,true] ∧ recover .hr "hāryam" = [false,true] ∧
    recover .kr "kṛtyam" = [false,true] ∧ recover .kr "kāryam" = [false,true] ∧
    recover (.pal .pac) "kāryam" = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ## Two spellings of the new moon

The Kāśikā explicitly refers both outputs to the later rule for a
person born at that time. Apply the non-name branch of B081, carrying
the feminine time word along as an identifier for each derivative.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.30.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.31.htm
-/

def born (u r : String) (temporal : Bool) : List (String × String) :=
  ((B038.moonNames u r temporal).filterMap Phonemes.slpToIAST?).flatMap fun w =>
    ((B081.stems (.born false) w).filterMap id).map fun d => (w,d)

def six : List (String × String) :=
  [("amāvasyā","āmāvasya"),("amāvasyā","amāvasyaka"),("amāvasyā","amāvasya"),
   ("amāvāsyā","āmāvāsya"),("amāvāsyā","amāvāsyaka"),("amāvāsyā","amāvāsya")]

-- coverage: 3.1.122 | born_exact | Both grades survive as inputs to the later birth rule precisely for temporal amā with vas.
-- coverage: 4.3.30 | born_exact | The two different time words both admit vun in addition to inherited aṇ.
-- coverage: 4.3.31 | born_exact | In the non-name setting a third derivative with plain a occurs under each time word.
-- connects: Panini.Batch.B038 | Panini.Batch.B081 | born_exact | The two licensed time words generate six distinct derivatives, preserving the original length contrast.
theorem born_exact (u r : String) (t : Bool) :
    born u r t = (if u = "amA" ∧ r = "vas" ∧ t = true then six else []) ∧
    ((born u r t).map Prod.snd).Nodup := by
  by_cases h : u = "amA" ∧ r = "vas" ∧ t = true
  · rcases h with ⟨rfl,rfl,rfl⟩
    constructor
    · rfl
    · change (six.map Prod.snd).Nodup
      decide
  · simp [born, B038.moonNames, h]

/-! ## Four conventional contexts of nī

The Vedic stems are given the same masculine singular ending as in
the cited forms. There is no Vedic accent computation. For the
specific southern fire compare the two independent conditions on
its origin and maintenance. Disesteem and detachment are separate
inputs in B038. We can recover their union from praṇāyya, not the
distinction between them.
-/

def leading (p : String) (r : B038.Reading) :=
  citation .masc (Phonemes.slpToIAST? (B038.lead p r)).toList

-- coverage: 3.1.123 | vedic_only | The long ī of the supplied Vedic pra and ud readings survives through nominative singular inflection.
-- connects: Panini.Batch.B038 | Panini.Grammar.Paradigm | vedic_only | Exactly the Vedic reading has the two special long-ī spellings among the candidate readings of nī.
theorem vedic_only (r : B038.Reading) :
    (leading "pra" r = ["praṇīyaḥ"] ↔ r = .vedic) ∧
    (leading "ud" r = ["unnīyaḥ"] ↔ r = .vedic) := by
  cases r with
  | southernFire a b => cases a <;> cases b <;> decide
  | esteemed b => cases b <;> decide
  | _ => decide

-- coverage: 3.1.127 | fire | Ānāyyaḥ requires the specified origin and noncontinuous maintenance. Failure of either test gives āneyaḥ.
-- connects: Panini.Batch.B038 | Panini.Grammar.Phonemes | fire | Keep the root and preverb fixed across both readings, checking the ordinary e grade against the special āy substitution.
theorem fire (origin continuous : Bool) :
    leading "A" (.southernFire origin continuous) =
      [if origin = true ∧ continuous = false then "ānāyyaḥ" else "āneyaḥ"] := by
  cases origin <;> cases continuous <;> rfl

-- coverage: 3.1.128 | esteem | For pra and nī the observed masculine singular identifies the union of disesteem and detachment, contrasting with esteem and the Vedic reading.
theorem esteem (r : B038.Reading) :
    (leading "pra" r = ["praṇāyyaḥ"] ↔ r = .esteemed false ∨ r = .detached) ∧
    leading "pra" (.esteemed true) = ["praṇeyaḥ"] := by
  cases r with
  | southernFire a b => cases a <;> cases b <;> decide
  | esteemed b => cases b <;> decide
  | _ => decide

/-! ## The six names in 3.1.129–130

The feminine dhāyyā is kept at the stem stage. For the other five
entries choose the gender of the conventional referent. The last two
refer to the same broad category, but require different companions.
The spelling sañcāyya represents a homorganic nasal. Only the spelling
in B038 is rendered. Kuṇḍapāyya has yat and an additional y under
the specific analysis of the Kāśikā. Its double y alone therefore
does not diagnose ṇyat.
-/

inductive NameKey where
  | ma | samNi | niCi | dha | kundaPa | samCi
  deriving DecidableEq, Repr

def NameKey.source : NameKey → String × String
  | .ma => ("","mA") | .samNi => ("sam","nI") | .niCi => ("ni","ci")
  | .dha => ("","DA") | .kundaPa => ("","pA") | .samCi => ("sam","ci")

def NameKey.companion : NameKey → B038.Companion
  | .kundaPa => .instrumental "kuRqa" | _ => .absent

def NameKey.referent : NameKey → B038.Referent
  | .ma => .measure | .samNi => .milkOffering | .niCi => .dwelling
  | .dha => .insertedKindlingVerse | .kundaPa | .samCi => .sacrifice

def NameKey.expected : NameKey → String
  | .ma => "pāyyam" | .samNi => "sānnāyyam" | .niCi => "nikāyyaḥ"
  | .dha => "dhāyyā" | .kundaPa => "kuṇḍapāyyaḥ" | .samCi => "sañcāyyaḥ"

def names (k : NameKey) (u : B038.Companion) (r : B038.Referent) :=
  let (p,root) := k.source
  let xs := ((B038.nameStem p root u r).bind Phonemes.slpToIAST?).toList
  match k with
  | .dha => xs
  | .ma | .samNi => citation .neuter xs
  | _ => citation .masc xs

-- coverage: 3.1.129 | paired | The four bases with their designated companions yield only their respective measure, offering, dwelling and verse readings.
-- coverage: 3.1.130 | paired | Both sacrificial names require that specific referent. The two independent sources give distinct masculine singulars.
-- connects: Panini.Batch.B038 | Panini.Grammar.Paradigm | paired | Feed the licensed short-a names into the gender-specific nominal paradigm with the distinct feminine stem preserved.
theorem paired (k : NameKey) (r : B038.Referent) :
    names k k.companion r = if r = k.referent then [k.expected] else [] := by
  cases k <;> cases r <;> rfl

-- coverage: 3.1.130 | instrumental | Among all modeled companions only the instrumental kuṇḍa gives the first sacrificial name, excluding its object reading.
theorem instrumental (u : B038.Companion) (r : B038.Referent) :
    names .kundaPa u r =
      if u = .instrumental "kuRqa" ∧ r = .sacrifice then ["kuṇḍapāyyaḥ"] else [] := by
  cases u with
  | absent => cases r <;> rfl
  | object s => cases r <;> rfl
  | instrumental s =>
    by_cases h : s = "kuRqa"
    · subst s
      cases r <;> rfl
    · cases r <;> simp [names, NameKey.source, B038.nameStem, h, citation]

theorem milk_link :
    names .samNi .absent .milkOffering =
      citation .neuter (Phonemes.slpToIAST? (B038.lead "sam" .curdsAndMilk)).toList ∧
    citation .neuter (Phonemes.slpToIAST? (B038.lead "sam" .plain)).toList =
      ["sanneyam"] := by
  exact ⟨rfl,rfl⟩

end Panini.Derivation.NyatSelection
