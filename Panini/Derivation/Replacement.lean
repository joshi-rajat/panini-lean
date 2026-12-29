import Panini.Substitution
import Panini.Batch.B003
import Panini.Batch.B068
import Panini.Batch.B148
import Panini.Batch.B155
import Panini.Batch.B160
import Panini.Batch.B161
import Panini.Batch.B173
import Panini.Derivation.RootChange

/-!
# From a genitive expression to the sounds that replace it

Kāśikā on 1.1.49–55, including the brū, cu/ku, akaṅ, tātaṅ and ap cases
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.35.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.97.htm

The scripts are analysed prescriptions with one sound per token, already
licensed unless a licensing test is given below. We retain the markers
until we have determined scope. We use the skOrder reading for a left
operand or an explicitly post-ablative right operand. No conflicting
markers, zero substitutes or general resolution of genitive syntax are
intended. As in B003, r is supplied on an edge when replacing ṛ or ṝ.
This fragment omits ḷ and whole-span prescriptions for individual liquids.
-/

namespace Panini.Derivation.Replacement

open Panini.Batch Panini.Substitution
open B003 (Form Script audible)

/-- The specific tātaṅ exception affects scope alone. -/
def restricted (xs : Script) : Bool :=
  xs.contains (.it "ṅ") && xs != B003.tatang

def mark (xs : Script) : SubstituteMark :=
  if restricted xs then .«ṅit»
  else if xs.contains (.it "ś") then .«śit» else .plain

def site (post : Bool) : Site :=
  if post then .rightAfterAblative else .left

def locus (post : Bool) (xs : Script) : Scope :=
  scope .skOrder (site post) (mark xs) (audible xs)

-- coverage: 1.1.52 | locus_eq | The plain one-sound case defaults to the final sound on a left operand.
-- coverage: 1.1.53 | locus_eq | A scope-restricting ṅ marker selects the final sound, with tātaṅ exempted.
-- coverage: 1.1.54 | locus_eq | A plain singleton in a post-ablative operand selects its initial sound.
-- coverage: 1.1.55 | locus_eq | A ś marker or multiple audible sounds select the whole span unless ṅ intervenes.
-- connects: Panini.Substitution | Panini.Batch.B003 | locus_eq | Derive the scope test on marked scripts from the abstract precedence rules.
theorem locus_eq (post : Bool) (xs : Script) :
    locus post xs =
      if restricted xs then .final
      else if xs.contains (.it "ś") || (audible xs).length > 1 then .whole
      else if post then .initial else .final := by
  unfold locus mark
  cases hr : restricted xs <;> cases hs : xs.contains (.it "ś") <;>
    cases post <;> by_cases h : 1 < (audible xs).length <;>
      simp [scope, site, h]

/-- Quotient for the liquid test only. All six aṇ vowels have the
same behaviour. h stands for the residue outside both relevant classes. -/
def liquidClass (s : String) : Sound :=
  if ["ṛ","ṝ"].contains s then .«ṛ»
  else if ["a","ā","i","ī","u","ū"].contains s then .a else .h

private theorem an_iff (s : String) :
    liquidClass s ∈ decode .a 1 ↔ ["a","ā","i","ī","u","ū"].contains s = true := by
  change liquidClass s ∈ [Sound.a, Sound.i, Sound.u] ↔ _
  by_cases h : ["ṛ","ṝ"].contains s = true
  · simp at h
    rcases h with rfl | rfl <;> decide
  · simp only [liquidClass, h, if_false]
    cases ["a","ā","i","ī","u","ū"].contains s <;> decide

-- coverage: 1.1.51 | r_eq | In the ṛ and ṝ fragment only a single aṇ substitute acquires a following r.
-- connects: Panini.Substitution | Panini.Batch.B003 | r_eq | Compare the aṇ decoder and the string-based liquid test for all bodies.
theorem r_eq (old : String) (body : Form) :
    rapara liquidClass "r" "l" old body = B003.withR old body := by
  match body with
  | [] | _ :: _ :: _ => rfl
  | [x] =>
    simp only [rapara, an_iff, B003.withR]
    cases hx : ["a","ā","i","ī","u","ū"].contains x <;>
      cases ho : ["ṛ","ṝ"].contains old <;>
      cases ha : ["a","ā","i","ī","u","ū"].contains old <;>
      simp only [liquidClass, ho, ha] <;> rfl

/-- Calculate size before r is supplied. Otherwise ar for a final ṛ
would wrongly acquire the scope of a two-sound substitute. -/
def render (whereTo : Scope) (old body : Form) : Form :=
  match whereTo with
  | .whole => body
  | .final => rapara liquidClass "r" "l" (old.getLast?.getD "") body
  | .initial => rapara liquidClass "r" "l" (old.head?.getD "") body

def effect (post : Bool) (old : Form) (xs : Script) : Form :=
  edit (locus post xs) old (render (locus post xs) old (audible xs))

/-- B003 gives initial priority in the intersection of the two edge
conditions. No assertion of a Sanskrit example in that intersection. -/
-- connects: Panini.Substitution | Panini.Batch.B003 | effect_eq | Agreement of the two edits off the overlap of post-ablative and restrictive ṅ.
theorem effect_eq (post : Bool) (old : Form) (xs : Script)
    (h : post = false ∨ restricted xs = false) :
    effect post old xs = B003.replaceAt post old xs := by
  unfold effect
  rw [locus_eq]
  unfold B003.replaceAt
  unfold restricted at *
  generalize (xs.contains (.it "ṅ") && xs != B003.tatang) = b at *
  cases post <;> cases b <;> simp only [Bool.not_false, Bool.not_true,
    Bool.true_and, Bool.false_and, Bool.false_eq_true, if_false, if_true] at *
  all_goals first | contradiction | split <;> simp [edit, render, r_eq] | simp [edit, render, r_eq]

/-- Even if a single target hides which edge was used, testing all
nonempty targets detects exactly the exceptional overlap. Two hosts
with the same tail and distinct first sounds suffice to distinguish it. -/
-- connects: Panini.Substitution | Panini.Batch.B003 | agreement_iff | Classify uniform equality of the two editors using nonempty targets, independently of lexical licensing.
theorem agreement_iff (post : Bool) (xs : Script) :
    (∀ w : Form, w ≠ [] → effect post w xs = B003.replaceAt post w xs) ↔
      post = false ∨ restricted xs = false := by
  refine ⟨fun h => ?_, fun hc w _ => effect_eq post w xs hc⟩
  cases post
  · exact Or.inl rfl
  cases hr : restricted xs
  · exact Or.inr rfl
  have h₁ := h ["k","g"] (by decide)
  have h₂ := h ["p","g"] (by decide)
  have hs : locus true xs = .final := by rw [locus_eq, if_pos hr]
  unfold restricted at hr
  simp only [effect, hs, edit, render, B003.replaceAt, hr, Bool.not_true, Bool.false_and,
    Bool.false_eq_true, if_false, if_true] at h₁ h₂
  have impossible := h₁.trans h₂.symm
  exact False.elim ((by decide : "k" ≠ "p") (List.cons.inj impossible).1)

theorem priority_probe :
    effect true ["a","n","a"] B003.akang = ["a","n","a","k"] ∧
    B003.replaceAt true ["a","n","a"] B003.akang = ["a","k","n","a"] := by decide


/-! In a relational pair, the named stem is the possessor of the
penultimate. Its genitive is bound. A bare pair of names instead supplies
two unresolved targets. A single word can consist of just one sound. -/

abbrev Terms := List (Genitive (Span String))

def parse : List B003.Genitive → Terms
  | [.name w] => [.unbound ⟨[],w,[]⟩]
  | [.name w, .upadha] | [.upadha, .name w] =>
    let owner : Genitive (Span String) := .bound ⟨[],w,[]⟩
    match w.reverse with
    | z :: y :: rest => [owner, .unbound ⟨rest.reverse,[y],[z]⟩]
    | _ => [owner]
  | [.name v,.name w] => [.unbound ⟨[],v,[]⟩, .unbound ⟨[],w,[]⟩]
  | _ => []

def applyTerms (terms : Terms) (post : Bool) (xs : Script) : Option Form :=
  match targets terms with
  | [t] =>
    if t.here.isEmpty || (audible xs).isEmpty then none
    else some (t.before ++ effect post t.here xs ++ t.after)
  | _ => none

def run (terms : List B003.Genitive) (post : Bool) (xs : Script) : Option Form :=
  applyTerms (parse terms) post xs

/-- A unique unbound target is necessary even when two sounds coincide. -/
-- coverage: 1.1.49 | apply_iff | One free genitive locates the nonempty target in this positive-length fragment.
-- connects: Panini.Batch.B003 | Panini.Substitution | apply_iff | State the full output criterion with a marked prescription and bound or unbound spans.
theorem apply_iff (terms : Terms) (post : Bool) (xs : Script) (out : Form) :
    applyTerms terms post xs = some out ↔
      ∃ t, targets terms = [t] ∧ t.here ≠ [] ∧ audible xs ≠ [] ∧
        t.before ++ effect post t.here xs ++ t.after = out := by
  unfold applyTerms
  match targets terms with
  | [] | _ :: _ :: _ => simp
  | [t] => simp [and_assoc]

/-- Away from r-supply the full edit is exactly onGenitive. -/
-- connects: Panini.Batch.B003 | Panini.Substitution | unexpanded | Scripts that require no added liquid pass through the existing span editor.
theorem unexpanded (terms : Terms) (post : Bool) (xs : Script)
    (h : ∀ t ∈ targets terms,
      render (locus post xs) t.here (audible xs) = audible xs) :
    applyTerms terms post xs =
      onGenitive .skOrder (site post) (mark xs) terms (audible xs) := by
  unfold applyTerms onGenitive
  generalize targets terms = ts at *
  match ts with
  | [] | _ :: _ :: _ => rfl
  | [t] =>
    have ht := h t (by simp)
    simp only [effect, ht, substitute]
    split <;> rfl

-- coverage: 1.1.49 | parse_agrees | Bare and relational genitives in either order, including rejection of unresolved or missing targets.
-- connects: Panini.Batch.B003 | Panini.Substitution | parse_agrees | Recover the complete batch interpretation of genitives via labelled spans for nonempty prescriptions.
theorem parse_agrees (terms : List B003.Genitive) (xs : Script)
    (hb : audible xs ≠ []) :
    run terms false xs = B003.fromGenitives terms xs := by
  have he : (audible xs).isEmpty = false := by simp [hb]
  have hf := fun old => effect_eq false old xs (Or.inl rfl)
  match terms with
  | [] | [.upadha] | [.upadha, .upadha] | [.name _,.name _] => rfl
  | a :: b :: _ :: _ => cases a <;> cases b <;> rfl
  | [.name w] =>
    simp [run, parse, applyTerms, targets, B003.fromGenitives, he, hf]
  | [.name w,.upadha] | [.upadha,.name w] =>
    simp only [run, parse, B003.fromGenitives]
    match w.reverse with
    | [] | [_] => rfl
    | _ :: _ :: _ => simp [applyTerms, targets, he, hf]

theorem rejects (post : Bool) (w : Form) (xs : Script) :
    run [.name w,.name w] post xs = none ∧
    run [.upadha,.name ["s"]] post xs = none ∧
    run [.name w] post [.it "ś"] = none := by
  refine ⟨rfl, rfl, ?_⟩
  simp [run, parse, applyTerms, targets, audible]

/-- Both the default and the relational site preserve the external frame. -/
-- coverage: 1.1.52 | final_and_internal | A plain singleton has final scope within the selected target, possibly the penultimate of a larger word.
-- connects: Panini.Batch.B003 | Panini.Substitution | final_and_internal | Relocate the same script to a penultimate singleton, keeping its following sound.
theorem final_and_internal (pre : Form) (old z x : String) :
    run [.name (pre ++ [old])] false [.sound x] =
      some (pre ++ B003.withR old [x]) ∧
    run [.upadha,.name (pre ++ [old,z])] false [.sound x] =
      some (pre ++ B003.withR old [x] ++ [z]) := by
  rw [parse_agrees _ _ (by simp [audible]), parse_agrees _ _ (by simp [audible]),
    (B003.relational_genitive pre old z _).1]
  simp [B003.fromGenitives, B003.replaceAt, audible]

theorem script_tests :
    run [.name ["k","ṛ"]] false [.sound "a"] = some ["k","a","r"] ∧
    run [.name ["s","u","dh","ā","t","ṛ"]] false B003.akang =
      some ["s","u","dh","ā","t","a","k"] ∧
    run [.name (audible B003.jas)] false B003.shi = some ["i"] ∧
    run [.name (audible B003.jas)] false [.sound "i"] = some ["a","i"] := by decide


/-!
## A relational genitive and a restricted replacement

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.89.htm
https://ashtadhyayi.com/sutraani/1/1/51
In the goh and velar examples B155 and B173 use SLP1, one character
per sound. Only consonants and the non-liquid vowel o are targeted here.
In particular U represents ū. The preceding material is kept opaque.
-/

def tokens (cs : List Char) : Form := cs.map String.singleton

def goh (prior ending : B155.Phones) : Option Form :=
  let w := tokens prior ++ ["g","o","h"]
  if B155.startsVowel ending then run [.name w,.upadha] false [.sound "U"]
  else some w

-- coverage: 1.1.49 | goh_agrees | Both genitives in the goh prescription yield only the penultimate as the replacement locus.
-- coverage: 6.4.89 | goh_agrees | Before a vowel change o to ū in goh, preserving preceding material and h, otherwise keep goh.
-- connects: Panini.Batch.B003 | Panini.Batch.B155 | goh_agrees | The genitive parse yields the full B155 alternatives in the goh environment.
theorem goh_agrees (prior ending : B155.Phones) (a : B155.AffixKind) (s : B155.Sense) :
    (goh prior ending).toList =
      (B155.longU prior ['g','o','h'] ending a s).map tokens := by
  cases h : B155.startsVowel ending
  · simp [goh, h, B155.longU, B155.atVowel, tokens]
    decide
  · rw [B155.goh_grade _ _ _ _ h]
    simp only [goh, h, if_true]
    rw [show tokens prior ++ ["g","o","h"] = (tokens prior ++ ["g"]) ++ ["o","h"] by simp,
      parse_agrees _ _ (by decide), (B003.relational_genitive _ _ _ _).2]
    simp [tokens]
    decide

/-- A multi-sound ṅ-marked body preserves all but the final ṛ of its
target. The first a alone would acquire r. -/
-- coverage: 1.1.51 | ak_not_ar | The size test is on the full substitute, so ak never picks up r from a displaced ṛ.
-- coverage: 1.1.53 | ak_not_ar | Only the marked version of ak preserves the preceding sounds.
theorem ak_not_ar (pre : Form) :
    run [.name (pre ++ ["ṛ"])] false B003.akang = some (pre ++ ["a","k"]) ∧
    run [.name (pre ++ ["ṛ"])] false [.sound "a"] = some (pre ++ ["a","r"]) ∧
    run [.name (pre ++ ["ṛ"])] false [.sound "a", .sound "k"] = some ["a","k"] := by
  have h := B003.liquid_and_scope pre
  refine ⟨?_, (final_and_internal pre "ṛ" "" "a").1, ?_⟩ <;>
    rw [parse_agrees _ _ (by decide)] <;> simp [B003.fromGenitives, h.2.1, h.2.2]

/-- In the gloss of 1.1.51 the effective substitute is ak. The added
a used to pronounce the script is absent before stem phonology. -/
def patronymic (a : B068.Affix) : Option String :=
  let w := ["s","u","dh","ā","t","ṛ"]
  if a ∈ B068.direct "sudhātṛ" then
    (run [.name w] false B003.akang).map String.join
  else none

-- coverage: 4.1.97 | sudhatr_comparison | Only iñ licenses the selected descent reading, where ṛ is replaced by ak.
-- connects: Panini.Batch.B003 | Panini.Batch.B068 | sudhatr_comparison | The marked script in B003 yields precisely the adjusted base licensed by B068.
theorem sudhatr_comparison (a : B068.Affix) :
    patronymic a = (if a = .«iñ» then some "sudhātak" else none) ∧
    patronymic a = (if a ∈ B068.direct "sudhātṛ" then
      some (B068.adjustedBase "sudhātṛ" a) else none) := by
  cases a <;> decide

theorem pronunciation_control :
    (run [.name ["s","u","dh","ā","t","ṛ"]] false
      [.sound "a",.sound "k",.sound "a",.it "ṅ"]).map String.join =
      some "sudhātaka" ∧ patronymic .«iñ» ≠ some "sudhātaka" := by decide


/-!
## Which sound of the velar series?

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.52.htm
Kāśikā on 1.1.50 uses precisely this example of similarity in quality.
Among the five velars, preserve voicing, lack of aspiration and the oral
articulation of c or j. Counting mismatches is one sufficient test on
this set. It assigns no universal ranking to kinds of proximity.
-/

def velars := B173.velarSeries.filterMap id

def voiced (x : Char) := ['j','g','G','N'].contains x

def distance (old candidate : Char) : Nat :=
  (voiced old != voiced candidate).toNat +
  (['K','G'].contains candidate).toNat +
  (candidate == 'N').toNat

def winners (old : Char) := nearest (distance old) velars

-- coverage: 1.1.50 | unique_velar | From five velars choose the unique oral unaspirated one with the voicing of c or j.
-- connects: Panini.Substitution | Panini.Batch.B173 | unique_velar | Compute the singleton nearest set for each eligible palatal using the B173 velar series.
theorem unique_velar (old : Char) (h : old = 'c' ∨ old = 'j') :
    winners old = [B173.velar old] ∧
    ∀ x ∈ velars, distance old x = 0 ↔ x = B173.velar old := by
  rcases h with rfl | rfl <;> constructor
  · decide
  · change ∀ x ∈ ['k','K','g','G','N'], _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl) <;> decide
  · decide
  · change ∀ x ∈ ['k','K','g','G','N'], _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl) <;> decide

theorem voicing_alone :
    nearest (fun x => (voiced 'c' != voiced x).toNat) velars = ['k','K'] ∧
    nearest (fun x => (voiced 'j' != voiced x).toNat) velars = ['g','G','N'] := by
  decide

/-- Preserve all nearest candidates and the preceding sounds. The input
already supplies the licensed affix and disambiguated lexical sense. -/
def palatal (s : B173.FinalSite) : List Form :=
  let w := tokens s.body.toList ++ [String.singleton s.last]
  if (s.last = 'c' ∨ s.last = 'j') ∧
     (s.affix = .ghan ∨ s.affix = .nyat ∨ s.listed = true) ∧ s.blocked = false then
    (winners s.last).filterMap fun k => run [.name w] false [.sound (String.singleton k)]
  else [w]

-- coverage: 7.3.52 | palatal_eq | For B173 contexts, nearest choice and final scope yield the velar change subject to the same lexical controls.
-- connects: Panini.Substitution | Panini.Batch.B173 | palatal_eq | Reconstruct every B173 result from candidate scoring and the lexical gate, with no lost or extra paths.
-- connects: Panini.Batch.B003 | Panini.Batch.B173 | palatal_eq | Apply the winning single sound through the genitive interpreter over the entire tokenized stem.
theorem palatal_eq (s : B173.FinalSite) :
    palatal s = [tokens s.body.toList ++ [String.singleton (B173.finalSound s)]] := by
  unfold palatal B173.finalSound
  dsimp only
  split
  next h =>
    rw [(unique_velar s.last h.1).1]
    simp only [List.filterMap_cons, (final_and_internal _ _ "" _).1, List.filterMap_nil]
    rcases h.1 with he | he <;> rw [he] <;> rfl
  · rfl

theorem velar_controls :
    palatal ⟨"pa",'c',.ghan,"",.ordinary⟩ = [["p","a","k"]] ∧
    palatal ⟨"tya",'j',.ghan,"",.ordinary⟩ = [["t","y","a","g"]] ∧
    palatal ⟨"Bu",'j',.ghan,"",.hand⟩ = [["B","u","j"]] ∧
    palatal ⟨"Bu",'j',.ghan,"",.ordinary⟩ = [["B","u","g"]] := by decide


/-!
## Post-ablative ap and the imperative exception

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.97.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.98.htm
We test only the six B148 triggers at the right member, before sandhi.
For tu and hi the choice is local to 7.1.35. Retained endings are given
in citation form, before any independent disappearance of hi.
-/

def water (left : String) (place : Bool) : Option String :=
  let w := ["a","p"]
  if left ∈ B148.apTriggers then
    let x := if left = "anu" ∧ place then "ū" else "ī"
    (run [.name w] true [.sound x]).map String.join
  else some (String.join w)

-- coverage: 1.1.54 | water_eq | An ablative left context gives an initial replacement in ap, keeping p.
-- coverage: 6.3.97 | water_eq | The ordinary six-trigger fragment gives īp unless the narrower locality condition holds.
-- coverage: 6.3.98 | water_eq | The locality sense after anu selects ū in place of the ordinary ī.
-- connects: Panini.Batch.B003 | Panini.Batch.B148 | water_eq | Recover B148's right member by applying the initial edit to the two sounds of ap.
theorem water_eq (left : String) (place : Bool) :
    water left place = some (B148.apRight left "ap" place) := by
  by_cases h : left = "anu" ∧ place = true
  · rcases h with ⟨rfl,rfl⟩
    decide
  by_cases hl : left ∈ B148.apTriggers <;>
    simp only [water, B148.apRight, hl, h, if_false, if_true] <;> rfl

theorem water_controls :
    water "anu" true = some "ūp" ∧ water "anu" false = some "īp" ∧
    water "dvi" true = some "īp" ∧ water "deva" true = some "ap" ∧
    run [.name ["a","p"]] false [.sound "ī"] = some ["a","ī"] := by decide

def imperative (blessing : Bool) (e : B161.Ending) : List String :=
  (B161.blessingChoices blessing e).filterMap fun choice =>
    if choice = "tātaṅ" then
      (run [.name (tokens e.text.toList)] false B003.tatang).map String.join
    else some choice

-- coverage: 7.1.35 | imperative_cases | Under the blessing license tu and hi each acquire the optional whole replacement tāt.
-- coverage: 1.1.53 | imperative_cases | The marker ṅ does not limit the special tātaṅ prescription to the final vowel.
-- connects: Panini.Batch.B161 | Panini.Batch.B003 | imperative_cases | Execute the selected tātaṅ branches, retaining the untouched alternatives once each.
theorem imperative_cases (b : Bool) (e : B161.Ending) :
    imperative b e =
      if b = true ∧ (e = .tu ∨ e = .hi) then [e.text,"tāt"] else [e.text] := by
  cases b <;> cases e <;> decide

theorem unnormalized_marker :
    substitute .skOrder .left .«ṅit» ["h","i"] (audible B003.tatang) =
      some ["h","t","ā","t"] ∧
    run [.name ["h","i"]] false B003.tatang = some ["t","ā","t"] := by decide


/-!
## Ś-marked singletons in both direct plurals

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.17.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.20.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.21.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.22.htm

au is a single sound. A marker at either end of the substitute is
effective. An independent luk decision bypasses positive replacement.
The results here are endings before stem changes and vowel sandhi.
-/

def oldPlural : B160.Direct → Script
  | .nom => B003.jas
  | .acc => B003.shas

def plural (u : B160.Usage) (b : B160.Nominal) (d : B160.Direct) : List Form :=
  let w := audible (oldPlural d)
  (B160.rewriteSup u b (.direct d .pl)).filterMap fun
    | .keep _ => some w
    | .replace "śi" => run [.name w] false B003.shi
    | .replace "śī" => run [.name w] false B003.longShi
    | .replace "auś" => run [.name w] false [.sound "au",.it "ś"]
    | .luk => some []
    | _ => none

-- coverage: 7.1.17 | pronoun_plural | A designated non-neuter a-final pronoun has ī replacing all of jas, with śas retained.
-- coverage: 7.1.20 | pronoun_plural | In the neuter of the same paradigm both plurals take i.
-- coverage: 1.1.55 | pronoun_plural | Marked śi and śī each replace both sounds of the target.
-- connects: Panini.Batch.B003 | Panini.Batch.B160 | pronoun_plural | Interpret the two ś-marked citations and ordinary retention using the original case distinction.
theorem pronoun_plural (u : B160.Usage) (w : B160.Word) (h : w.getLast? = some 'a')
    (d : B160.Direct) :
    plural u ⟨w,.pronoun,false⟩ .nom = [["ī"]] ∧
    plural u ⟨w,.pronoun,false⟩ .acc = [["a","s"]] ∧
    plural u ⟨w,.pronoun,true⟩ d = [["i"]] := by
  unfold plural
  rw [(B160.pronounJasOnly u w h).1, (B160.pronounJasOnly u w h).2,
    B160.neuterPlural u d w .pronoun (Or.inr rfl)]
  cases d <;> exact ⟨rfl,rfl,rfl⟩

-- coverage: 7.1.21 | eight_plural | In the long ā branch auś gives a single au in both direct plural slots.
-- coverage: 7.1.22 | eight_plural | Unchanged aṣṭan undergoes luk, distinguishable from a failure to find a target.
-- connects: Panini.Batch.B003 | Panini.Batch.B160 | eight_plural | Compare a postposed ś marker with numeral luk in the two readings of eight.
theorem eight_plural (u : B160.Usage) (d : B160.Direct) :
    plural u ⟨"aṣṭā".toList,.numeral "aṣṭan".toList,false⟩ d = [["au"]] ∧
    plural u ⟨"aṣṭan".toList,.numeral "aṣṭan".toList,false⟩ d = [[]] ∧
    run [.name (audible (oldPlural d))] false [.sound "au"] = some ["a","au"] := by
  cases d <;> exact ⟨rfl,rfl,rfl⟩


/-!
## Whole-root substitution with all personal perfect continuations

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.41.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.53.htm

The i of the citations vaci and vayi is for pronunciation. We start
from the audible roots, treating a retained ve as a distinct path.
Only the three third-person slots and two sources of RootChange are in
view. The downstream tracks are reused without changing their order.
-/

open RootChange (Source Route Trace)
open B063 (Count)

def base : Source → Form
  | .speak => ["b","r","ū"]
  | .weave => ["v","e"]

def script : Source → Script
  | .speak => [.sound "v", .sound "a", .sound "c"]
  | .weave => [.sound "v", .sound "a", .sound "y"]

/-- On these two sources only, any nonempty target would be replaced
in full. The original choice of target is independently checked below. -/
-- coverage: 1.1.55 | whole_root | Neither vac nor vay is confined to the last sound of its target.
theorem whole_root (s : Source) (w : Form) (h : w ≠ []) :
    run [.name w] false (script s) = some (audible (script s)) := by
  rw [parse_agrees _ _ (by cases s <;> decide)]
  simp [B003.fromGenitives, h]
  cases s <;> rfl

/-- Separate optionality from sound replacement. No retained brū is
offered before these personal perfect endings. -/
def stems (s : Source) (n : Count) : List Form :=
  if Grammar.Perfect.classes n = [.ardhadhatuka] then
    let changed := (run [.name (base s)] false (script s)).toList
    match s with
    | .speak => changed
    | .weave => base s :: changed
  else []

def paths (s : Source) (n : Count) : List Route :=
  (stems s n).filterMap fun
    | ["v","a","c"] => some .vac
    | ["v","e"] => some .ve
    | ["v","a","y"] => some .vay
    | _ => none

-- coverage: 2.4.53 | paths_eq | The sole candidate before the selected ārdhadhātuka liṭ is the complete replacement vac.
-- coverage: 2.4.41 | paths_eq | In the same liṭ slots ve and whole-root vay are separately preserved.
-- connects: Panini.Batch.B003 | Panini.Derivation.RootChange | paths_eq | Route selection by actual replacement leaves no unrecognized or duplicated stem.
-- connects: Panini.Grammar.Perfect | Panini.Derivation.RootChange | paths_eq | The personal perfect's affix class supplies the common context of both lexical rules.
theorem paths_eq (s : Source) (n : Count) :
    paths s n = RootChange.routes s n ∧
    (stems s n).map String.join = (paths s n).map Route.raw := by
  obtain ⟨h,_,hs,hw,_⟩ := RootChange.replacements n
  have e := whole_root s (base s) (by cases s <;> decide)
  unfold paths stems
  simp only [h, if_true, e]
  cases s
  · rw [hs]
    exact ⟨rfl,rfl⟩
  · rw [hw]
    exact ⟨rfl,rfl⟩

def continuePerfect (s : Source) (n : Count) : List Trace :=
  (paths s n).flatMap fun path =>
    (RootChange.tracks path n).flatMap fun stage =>
      (stage.attach n).filterMap fun joined =>
        (Grammar.Perfect.atPause joined.toList).map fun word =>
          ⟨s,n,path,stage,joined,word⟩

-- connects: Panini.Derivation.RootChange | Panini.Grammar.Perfect | perfect_eq | Replacing roots through marked scripts preserves every ordered trace through the pause form.
theorem perfect_eq (s : Source) (n : Count) :
    continuePerfect s n = RootChange.derive s n := by
  unfold continuePerfect
  rw [(paths_eq s n).1]
  rfl

/-- The downstream inverse recovers a unique trace. Its route must
spell an actual output of the upstream genitive analysis or retention. -/
-- connects: Panini.Batch.B003 | Panini.Derivation.RootChange | trace_recovers_stem | Each successful surface trace determines an admitted pre-reduplication stem.
theorem trace_recovers_stem (s : Source) (n : Count) (t : Trace)
    (h : t ∈ continuePerfect s n) :
    RootChange.analyse t.surface = [t] ∧
    ∃ w ∈ stems s n, String.join w = t.route.raw := by
  rw [perfect_eq] at h
  refine ⟨RootChange.round_trip s n t h, ?_⟩
  have hr := ((RootChange.derive_iff s n t).mp h).2.2.1
  rw [← (paths_eq s n).1] at hr
  rw [← List.mem_map, (paths_eq s n).2]
  exact List.mem_map_of_mem hr

end Panini.Derivation.Replacement
