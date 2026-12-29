import Std

/-!
# Cross-checks on 1.1.41–60

These are small derivational experiments. Inputs already have grammatical
analyses, including it letters, licensing of the individual prescriptions,
and boundaries. A token denotes a single sound, including e.g. "dh" or "ai".
All forms are intermediate unless specified. The negative computations test
the consequences of dropping particular restrictions.

Sūtra text and numbering follow
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt .
The links to the Aṣṭādhyāyī Explorer below refer to S. C. Vasu's commentary.
-/

namespace Panini.Batch.B003

abbrev Form := List String

def vowel (s : String) : Bool :=
  ["a","ā","i","ī","u","ū","ṛ","ṝ","ḷ","e","ai","o","au"].contains s

/-- The distinction survives even where two technical expressions are
pronounced identically after the deletion of indicatory letters. -/
inductive Sign where
  | sound (s : String)
  | it (s : String)
  deriving Repr, DecidableEq

abbrev Script := List Sign

def audible (xs : Script) : Form :=
  xs.filterMap fun
    | .sound s => some s
    | .it _ => none

/-!
## Replacement and the domain of r

https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.51/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.52/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.53/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.54/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.55/
https://brijs.github.io/ashtadhyayi-explorer/sutra/7.1.35/

Prescriptions here select a single nonempty target, with the given first
sound singled out in the post-ablative case. We count the audible substitute
before supplying the liquid. Only the ṛ-class is considered for 1.1.51.
The ṅ exception for a selected tātaṅ branch of 7.1.35 is local. We make
no general claim about the relative order for other conflicting markers.
-/

def withR (old : String) (body : Form) : Form :=
  match body with
  | [x] =>
    if ["ṛ","ṝ"].contains old && ["a","ā","i","ī","u","ū"].contains x then [x,"r"]
    else [x]
  | _ => body

def tatang : Script := [.sound "t", .sound "ā", .sound "t", .it "ṅ"]

def replaceAt (postAblative : Bool) (old : Form) (xs : Script) : Form :=
  let body := audible xs
  let restricted := xs.contains (.it "ṅ") && xs != tatang
  if !restricted && (xs.contains (.it "ś") || body.length > 1) then body
  else if postAblative then withR (old.head?.getD "") body ++ old.tail
  else old.dropLast ++ withR (old.getLast?.getD "") body

def akang : Script := [.sound "a", .sound "k", .it "ṅ"]

/-- A single i in place of ṝ gives ir, but the two sounds of akaṅ in
place of ṛ in sudhātṛ call for neither ar-k nor ak-r. Dropping just the
ṅ marker would cause the entire stem to disappear. -/
theorem liquid_and_scope (pre : Form) :
    replaceAt false (pre ++ ["ṝ"]) [.sound "i"] = pre ++ ["i","r"] ∧
    replaceAt false (pre ++ ["ṛ"]) akang = pre ++ ["a","k"] ∧
    replaceAt false (pre ++ ["ṛ"]) [.sound "a", .sound "k"] = ["a","k"] := by
  change ((pre ++ ["ṝ"]).dropLast ++
      withR ((pre ++ ["ṝ"]).getLast?.getD "") ["i"] = pre ++ ["i","r"]) ∧
    ((pre ++ ["ṛ"]).dropLast ++
      withR ((pre ++ ["ṛ"]).getLast?.getD "") ["a","k"] = pre ++ ["a","k"]) ∧
    (["a","k"] : Form) = ["a","k"]
  simp
  decide

/-- Both distinct imperative endings converge in the selected branch.
The usual ṅit result for akaṅ, of equal marker type, remains final. -/
theorem ngit_contrast :
    replaceAt false ["t","u"] tatang = ["t","ā","t"] ∧
    replaceAt false ["h","i"] tatang = ["t","ā","t"] ∧
    replaceAt false ["s","u","dh","ā","t","ṛ"] akang = ["s","u","dh","ā","t","a","k"] := by
  decide

/-- The ī of 7.2.83 applied after ās to ana. The second computation is
the wrong edge if the post-ablative restriction is ignored. -/
theorem as_ana_contrast :
    replaceAt true ["a","n","a"] [.sound "ī"] = ["ī","n","a"] ∧
    replaceAt false ["a","n","a"] [.sound "ī"] = ["a","n","ī"] := by decide

/-- For a three-sound target beginning and ending in a, the final
and initial prescriptions can look identical only for an identity edit.
This is a probe of the two scopes, independent of lexical licensing. -/
theorem fixed_edge_iff (y z : String) :
    replaceAt false ["a",y,"a"] [.sound z] =
    replaceAt true ["a",y,"a"] [.sound z] ↔ z = "a" := by
  change (["a",y,z] : Form) = [z,y,"a"] ↔ z = "a"
  constructor
  · intro h
    exact (List.cons.inj h).1.symm
  · rintro rfl
    rfl

-- coverage: 1.1.51 | liquid_and_scope | Compare i for ṝ with the two-sound akaṅ for ṛ, preserving the prefix.
-- coverage: 1.1.52 | fixed_edge_iff | Ordinary final and post-ablative initial edits of a-C-a agree only on identity replacement.
-- coverage: 1.1.53 | ngit_contrast | Final akaṅ on sudhātṛ with the local tātaṅ exception for tu and hi.
-- coverage: 1.1.54 | as_ana_contrast | Post-ablative ī on ana after ās compared with the default edge.

/-!
## Identical audible endings, different effects

https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.42/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.43/
https://brijs.github.io/ashtadhyayi-explorer/sutra/6.4.8/
https://avg-sanskrit.org/sutras/7-1-19.html
https://avg-sanskrit.org/sutras/7-1-20.html
https://akshara.ru/sutraani/7/1/72
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.47/

For the non-neuter test we isolate the lengthening of a before final n
as in rājan. For the neuter test we isolate 7.1.72 before the substitutes
of 7.1.19–20 on stems ending in a vowel and a single jhaL consonant.
The input omits the vocative, lexical overrides and competing augments.
-/

def jas : Script := [.it "j", .sound "a", .sound "s"]
def shas : Script := [.it "ś", .sound "a", .sound "s"]
def shi : Script := [.it "ś", .sound "i"]
def longShi : Script := [.it "ś", .sound "ī"]

def sut : List Script :=
  [[.sound "s", .it "u"], [.sound "au"], jas,
   [.sound "a", .sound "m"], [.sound "au", .it "ṭ"]]

def strong (neuter : Bool) (ending : Script) : Bool :=
  ending == shi || (!neuter && sut.contains ending)

/-- Lengthening step only on an ordinary non-vocative non-neuter -an stem. -/
def anStem (pre : Form) (ending : Script) : Form :=
  pre ++ [if strong false ending then "ā" else "a", "n"]

/-- No function of just the audible ending can produce the right stem
length in both these slots, for *any* common stem prefix. -/
theorem as_underdetermines (pre : Form) :
    ¬ ∃ f : Form → Form, f (audible jas) = anStem pre jas ∧
                         f (audible shas) = anStem pre shas := by
  rintro ⟨f, h, k⟩
  have e : pre ++ ["ā","n"] = pre ++ ["a","n"] := h.symm.trans k
  have hne : (["ā","n"] : Form) ≠ ["a","n"] := by decide
  exact hne (List.append_cancel_left e)

theorem shi_whole :
    audible jas = audible shas ∧
    replaceAt false (audible jas) shi = ["i"] ∧
    replaceAt false (audible shas) shi = ["i"] ∧
    replaceAt false (audible shas) [.sound "i"] = ["a","i"] := by decide

/-- Sound-by-sound right-to-left search for the last vowel, expressed
on reversed inputs. A vowel-less host fails. -/
def insertRev (extra : Form) : Form → Option Form
  | [] => none
  | x :: xs =>
    if vowel x then some (extra.reverse ++ x :: xs)
    else (insertRev extra xs).map (x :: ·)

def mit (host extra : Form) : Option Form :=
  (insertRev extra host.reverse).map List.reverse

/-- An augment in the root masj under 7.1.60 is the named exception
to the placement of num. The root analysis is supplied separately. -/
def num (masjRoot : Bool) (base : Form) : Option Form :=
  if masjRoot && base == ["m","a","s","j"] then some ["m","a","s","n","j"]
  else mit base ["n"]

theorem masj_counterexample :
    num true ["m","a","s","j"] = some ["m","a","s","n","j"] ∧
    num false ["m","a","s","j"] = some ["m","a","n","s","j"] := by decide

/-- Domain: neuter nominative or accusative, dual or plural, ordinary
jhaL-final stem. The caller supplies a licensed source and substitute.
The augment belongs to the stem, before the ending is attached. -/
def neuterJoin (stem : Form) (src dst : Script) : Option Form :=
  let newStem := if strong true dst then num false stem else some stem
  newStem.map (· ++ replaceAt false (audible src) dst)

theorem dual_vs_plural (pre : Form) (v c : String)
    (hv : vowel v = true) (hc : vowel c = false) :
    neuterJoin (pre ++ [v,c]) jas shi = some (pre ++ [v,"n",c,"i"]) ∧
    neuterJoin (pre ++ [v,c]) shas shi = some (pre ++ [v,"n",c,"i"]) ∧
    neuterJoin (pre ++ [v,c]) [.sound "au"] longShi = some (pre ++ [v,c,"ī"]) ∧
    neuterJoin (pre ++ [v,c]) [.sound "au", .it "ṭ"] longShi = some (pre ++ [v,c,"ī"]) := by
  have h1 : strong true shi = true := rfl
  have h2 : strong true longShi = false := rfl
  have h3 : replaceAt false (audible jas) shi = ["i"] := rfl
  have h4 : replaceAt false (audible shas) shi = ["i"] := rfl
  have h5 : replaceAt false (audible [.sound "au"]) longShi = ["ī"] := rfl
  have h6 : replaceAt false (audible [.sound "au", .it "ṭ"]) longShi = ["ī"] := rfl
  simp [neuterJoin, h1, h2, h3, h4, h5, h6, num, mit, insertRev, hv, hc]

/-- In jagat + śi, adding num after joining produces an ending-final n. -/
theorem jagat_wrong_order :
    neuterJoin ["j","a","g","a","t"] shas shi = some ["j","a","g","a","n","t","i"] ∧
    num false (["j","a","g","a","t"] ++ audible shi) =
      some ["j","a","g","a","t","i","n"] := by decide

-- coverage: 1.1.42 | dual_vs_plural | Neuter jhaL-final stems before short śi and long śī in both direct cases.
-- coverage: 1.1.43 | as_underdetermines | Equal audible jas and śas cannot decide strong-case lengthening on a non-neuter an stem.
-- coverage: 1.1.47 | masj_counterexample | Compare the exceptional masj insertion site with regular last-vowel num.
-- coverage: 1.1.55 | shi_whole | With and without ś as it on the one-sound replacement of jas and śas.

/-!
## Two genitives within a single prescription

Kāśikā and Nyāsa on 1.1.49 and 6.4.89:
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.49.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.89.htm

The two supported syntactic patterns have one name, alone or with the
relational noun upadhā. The latter takes the name as its possessor, leaving
only upadhā to express the target of replacement. We use goh as named in
the rule, without deciding whether guṇa has actually been performed.
-/

inductive Genitive where
  | name (w : Form)
  | upadha
  deriving Repr, DecidableEq

def fromGenitives (terms : List Genitive) (xs : Script) : Option Form :=
  match terms with
  | [.name w] => if w.isEmpty then none else some (replaceAt false w xs)
  | [.name w, .upadha] | [.upadha, .name w] =>
    match w.reverse with
    | z :: y :: rest => some (rest.reverse ++ replaceAt false [y] xs ++ [z])
    | _ => none
  | _ => none

theorem relational_genitive (pre : Form) (y z : String) (xs : Script) :
    fromGenitives [.upadha, .name (pre ++ [y,z])] xs =
      some (pre ++ replaceAt false [y] xs ++ [z]) ∧
    fromGenitives [.name (pre ++ [y,z]), .upadha] xs =
      some (pre ++ replaceAt false [y] xs ++ [z]) := by
  simp [fromGenitives]

theorem goh_contrast :
    fromGenitives [.upadha, .name ["g","o","h"]] [.sound "ū"] = some ["g","ū","h"] ∧
    fromGenitives [.name ["g","o","h"]] [.sound "ū"] = some ["g","o","ū"] ∧
    fromGenitives [.name ["g","o","h"], .name ["a","s"]] [.sound "ū"] = none := by decide

-- coverage: 1.1.49 | goh_contrast | Resolve a second genitive by possession in upadhāyā gohaḥ and contrast an isolated genitive.

/-!
## Shortening and saṃprasāraṇa

https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.48/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.50/
https://avg-sanskrit.org/avgclasses/Books%26PDFs/Handouts/05-Phonetics%20shlokas.pdf
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.45.htm

This overlap test measures just one phonetic criterion. Each candidate
short vowel here has one place. For eC, the common guttural place of a
would create a tie if 1.1.48 did not restrict the candidates to iK.
For v a mere overlap test is insufficient even with iK. We therefore
check the independent yaṆ/iK correspondence of the Bālamanoramā.
-/

def shortIK : Form := ["i","u","ṛ","ḷ"]
def ec : Form := ["e","o","ai","au"]
def yan : Form := ["y","v","r","l"]

def places : String → List String
  | "a" => ["throat"]
  | "i" | "y" => ["palate"]
  | "u" => ["lips"]
  | "ṛ" | "r" => ["roof"]
  | "ḷ" | "l" => ["teeth"]
  | "e" | "ai" => ["throat","palate"]
  | "o" | "au" => ["throat","lips"]
  | "v" => ["teeth","lips"]
  | _ => []

def overlapping (x : String) (pool : Form) : Form :=
  pool.filter fun y => (places x).any fun p => (places y).contains p

def shortEC (x : String) : Option String :=
  if ec.contains x then
    match overlapping x shortIK with
    | [y] => some y
    | _ => none
  else none

theorem excluded_tie {x : String} (hx : x ∈ ec) :
    ∃ y, shortEC x = some y ∧ overlapping x shortIK = [y] ∧
      overlapping x ("a" :: shortIK) = ["a",y] ∧ y ≠ "a" := by
  simp [ec] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨"i", by decide⟩
  · exact ⟨"u", by decide⟩
  · exact ⟨"i", by decide⟩
  · exact ⟨"u", by decide⟩

def vocalize (x : String) : Option String := (yan.zip shortIK).lookup x

theorem overlap_insufficient :
    overlapping "v" shortIK = ["u","ḷ"] ∧ vocalize "v" = some "u" ∧
    overlapping "y" shortIK = ["i"] ∧ overlapping "r" shortIK = ["ṛ"] ∧
    overlapping "l" shortIK = ["ḷ"] := by decide

/-- Exactly one of the four glides fails the singleton overlap test. -/
theorem glide_exception {x : String} (hx : x ∈ yan) :
    overlapping x shortIK ≠ (vocalize x).toList ↔ x = "v" := by
  simp [yan] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> decide

/-!
Kāśikā and Bālamanoramā on the mixed option for śvi:
https://avg-sanskrit.org/sutras/1-1-44.html
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.30.htm
https://akshara.ru/sutraani/6/1/30

Only the root-level decision before reduplication is modelled. The
positive branch retains the new vowel alone before the old i (6.1.108).
The negative branch leaves śvi intact. In the liṭ kit context the
operation was already available via 6.1.15, unlike liṭ without kit or
yaṅ. We compare with the erroneous procedure of just adding a positive
branch to the earlier obligatory outcome.
-/

inductive Environment where
  | litKit | litNonKit | yang
  deriving Repr, DecidableEq

def prior (e : Environment) : Bool := e == .litKit

def rootStage (perform : Bool) : Option Form :=
  if perform then (vocalize "v").map (fun x => ["ś", x])
  else some ["ś","v","i"]

def alternatives (cancel : Bool) (e : Environment) : List Form :=
  [prior e && !cancel, true].filterMap rootStage

theorem mixed_option (e : Environment) :
    alternatives true e = [["ś","v","i"],["ś","u"]] ∧
    (["ś","v","i"] ∉ alternatives false e ↔ e = .litKit) := by
  cases e <;> decide

-- coverage: 1.1.44 | mixed_option | Omitting cancellation loses the unreduced śvi branch precisely in liṭ kit in this fragment.
-- coverage: 1.1.45 | glide_exception | The ordered yaṆ to iK pairing resolves the place-overlap tie for v.
-- coverage: 1.1.48 | excluded_tie | Restricting to short iK excludes a competing a for every eC vowel.
-- coverage: 1.1.50 | overlap_insufficient | Compare candidates sharing at least one place, showing the limitation of that criterion.

/-!
## The indeclinable designation and actual loss

https://avg-sanskrit.org/sutras/1-1-41.html
https://avg-sanskrit.org/sutras/2-4-18.html
https://avg-sanskrit.org/sutras/2-4-82.html
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.83.htm
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.2.47/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.60/

At the stem stage, apply just the eC part of neuter shortening.
At the sup stage, inspect the nominative singular before coalescence.
For an a-final avyayībhāva the exception 2.4.83 gives am, so that
indeclinability alone does not imply the disappearance of su.
Other compounds here have no independent source of avyaya status.
Their su is displayed before other prescriptions concerning that ending.
-/

inductive Kind where
  | avyayibhava | ordinaryNeuter | ordinaryNonNeuter
  deriving Repr, DecidableEq

def stemStage (k : Kind) (stem : Form) : Form :=
  if k == .ordinaryNonNeuter then stem
  else match stem.getLast?.bind shortEC with
    | some y => stem.dropLast ++ [y]
    | none => stem

def suStage (k : Kind) (stem : Form) : Form :=
  if k == .avyayibhava then
    if (stemStage k stem).getLast? == some "a" then ["a","m"] else []
  else ["s"]

/-- The local slot has a nonempty antecedent. The distinction matters
even when an absent slot and a lost slot sound alike. -/
def lopa (old now : Form) : Bool := !old.isEmpty && now.isEmpty

theorem indeclinable_luk_iff (k : Kind) (stem : Form) :
    lopa ["s"] (suStage k stem) = true ↔
    k = .avyayibhava ∧ (stemStage k stem).getLast? ≠ some "a" := by
  cases k <;> simp [lopa, suStage, Bool.beq_eq_decide_eq]

theorem compound_contrast :
    stemStage .avyayibhava ["u","p","a","g","o"] = ["u","p","a","g","u"] ∧
    suStage .avyayibhava ["u","p","a","g","o"] = [] ∧
    suStage .avyayibhava ["u","p","a","k","u","m","bh","a"] = ["a","m"] ∧
    stemStage .ordinaryNeuter ["a","t","i","r","ai"] = ["a","t","i","r","i"] ∧
    stemStage .ordinaryNonNeuter ["a","t","i","r","ai"] = ["a","t","i","r","ai"] := by
  decide

-- coverage: 1.1.41 | indeclinable_luk_iff | On analysed compounds, isolate su loss and its a-final avyayībhāva exception.

/-!
## Which properties survive a substitution?

Vasu on the ktvā → lyap example, āgam + lyap, kau staḥ, and pā + atus:
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.46/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.56/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.57/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.58/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.59/

Classifications are local. The test of iṭ inspects only the onset
condition of 7.2.35 in an otherwise eligible ārdhadhātuka environment.
No general iṭ entitlement is inferred. For tuk the host is the root.
-/

def edge (base : Form) (aug : Script) : Option Form :=
  match aug.contains (.it "ṭ"), aug.contains (.it "k") with
  | true, false => some (audible aug ++ base)
  | false, true => some (base ++ audible aug)
  | _, _ => none

def iT : Script := [.sound "i", .it "ṭ"]
def tuk : Script := [.sound "t", .it "u", .it "k"]
def ktva : Script := [.it "k", .sound "t", .sound "v", .sound "ā"]
def lyap : Script := [.it "l", .sound "y", .it "p"]

/-- Test the inherited gerund function and the current visible onset
independently. Inputs range over ktvā and its substitute in this example. -/
def gerundStep (source current : Script) : Bool × Option Form :=
  let body := audible current
  let hit := body.head?.any fun s => !(vowel s) && s != "y"
  (source == ktva, if hit then edge body iT else some body)

theorem gerund_contrast :
    gerundStep ktva ktva = (true, some ["i","t","v","ā"]) ∧
    gerundStep ktva lyap = (true, some ["y"]) ∧
    (gerundStep lyap lyap).1 = false ∧
    edge (audible lyap) iT = some ["i","y"] := by decide

/-- Record the location of an edit with both the original and the new
form. Absence of a following cause is represented by none. -/
structure Trigger where
  affix : Form
  reduplicates : Bool
  deriving Repr, DecidableEq

structure LocalEdit where
  before : Form
  old : Form
  now : Form
  after : Form
  cause : Option Trigger
  deriving Repr, DecidableEq

def LocalEdit.surface (e : LocalEdit) := e.before ++ e.now ++ e.after
def LocalEdit.original (e : LocalEdit) := e.before ++ e.old ++ e.after

inductive Purpose where
  | preceding
  | padaEnd
  | copy
  deriving Repr, DecidableEq

/-- 'preceding' excludes all special cases of 1.1.58. We give separate
computations for the pada boundary and for the reduplicative copy. -/
def view (e : LocalEdit) (q : Purpose) : Form :=
  let permitted := match q with
    | .preceding => e.cause.isSome
    | .padaEnd => false
    | .copy => e.cause.any fun t => t.reduplicates && t.affix.head?.any vowel
  match e.old with
  | [x] => if permitted && vowel x then e.original else e.surface
  | _ => e.surface

/-- In āgam + lyap the vanished m cannot hide the short a for 6.1.71.
The flag tests a counterfactual restoration of the consonant. -/
def afterGam (restoreM : Bool) : Option Form :=
  let edit : LocalEdit := ⟨["ā","g","a"], ["m"], [], [], some ⟨audible lyap, false⟩⟩
  let test := if restoreM then edit.original else view edit .preceding
  let base := if lyap.contains (.it "p") && test.getLast? == some "a"
    then edge edit.surface tuk else some edit.surface
  base.map (· ++ audible lyap)

/-- Compare the two actual host edges, including the wrong result if the
invisible m were counted for the preceding short-vowel test. -/
theorem augment_hosts :
    edge (audible ktva) iT = some ["i","t","v","ā"] ∧
    afterGam false = some ["ā","g","a","t","y"] ∧
    afterGam true = some ["ā","g","a","y"] := by decide

def lostFinal (pre : Form) (x : String) (t : Trigger) : LocalEdit :=
  ⟨pre, [x], [], [], some t⟩

/-- The stems heard after removing u and m are indistinguishable. No
transformation of the audible material alone can answer both queries. -/
theorem preceding_needs_history (pre : Form) (t : Trigger) :
    ¬ ∃ f : Form → Form, ∀ x, f (lostFinal pre x t).surface =
      view (lostFinal pre x t) .preceding := by
  rintro ⟨f, h⟩
  have e : pre ++ ["u"] ++ [] = pre ++ [] ++ [] := (h "u").symm.trans (h "m")
  have hlen := congrArg List.length e
  simp at hlen

/-- A different ambiguity from that in the preceding theorem: the very
existence of an earlier occupant cannot be recovered from the output. -/
theorem lopa_needs_history (pre post : Form) :
    ¬ ∃ f : Form → Bool, ∀ old : Form,
      f (LocalEdit.surface ⟨pre, old, [], post, none⟩) = lopa old [] := by
  rintro ⟨f, h⟩
  have e : true = false := (h ["a"]).symm.trans (h [])
  contradiction

/-- Check the input condition of 6.1.78 for the fixed left word kau.
The missing a of as must not count as an audible onset of the next word. -/
def auWouldChange (next : Form) : Bool := next.head?.any vowel

theorem kau_stah :
    let e : LocalEdit := ⟨[], ["a"], [], ["s","t","a","ḥ"], some ⟨["t","a","ḥ"], false⟩⟩
    lopa e.old e.now = true ∧
    auWouldChange (view e .padaEnd) = false ∧
    auWouldChange (view e .preceding) = true := by decide

/-- A schematic reduplication step. The copy function is allowed to fail,
for example if the copy input has lost its sole vowel. -/
def copyStep (copy : Form → Option Form) (e : LocalEdit) : Option Form :=
  (copy (view e .copy)).map (· ++ e.surface)

/-- The deferred reading copies the original first and then performs
the base edit. The fixed edit here does not inspect the copy. -/
def deferEdit (copy : Form → Option Form) (e : LocalEdit) : Option Form := do
  let part ← copy e.original
  return part ++ e.before ++ e.now ++ e.after

/-- Agreement of the Kāśikā's temporary restoration and postponement
as in the Siddhāntakaumudī, for one licensed change of a single vowel.
Both calculations keep the change in the base even on success. -/
theorem copy_agreement (copy : Form → Option Form) (pre post output rest : Form)
    (x onset : String) (hx : vowel x = true) (ho : vowel onset = true) :
    let e : LocalEdit := ⟨pre, [x], output, post, some ⟨onset :: rest, true⟩⟩
    copyStep copy e = deferEdit copy e := by
  dsimp only
  simp [copyStep, deferEdit, view, hx, ho, LocalEdit.surface, LocalEdit.original,
    List.append_assoc]
  cases copy (pre ++ x :: post) <;> rfl

/-- The simple CV case of copy shortening, restricted to long ā. -/
def copyLongA : Form → Option Form
  | [c,"ā"] => if vowel c then none else some [c,"a"]
  | _ => none

theorem pa_atus :
    let t : Trigger := ⟨["a","t","u","s"], true⟩
    let e := lostFinal ["p"] "ā" t
    copyLongA e.surface = none ∧
    (copyStep copyLongA e).map (· ++ t.affix) = some ["p","a","p","a","t","u","s"] ∧
    copyStep copyLongA (lostFinal ["p"] "ā" ⟨t.affix,false⟩) = none ∧
    copyStep copyLongA (lostFinal ["p"] "ā" ⟨["t","a"],true⟩) = none := by decide

-- coverage: 1.1.46 | augment_hosts | iṭ preceding the suffix contrasts with tuk following the reduced root before lyap.
-- coverage: 1.1.56 | gerund_contrast | Gerund status survives ktvā to lyap but the iṭ onset test uses the current sounds.
-- coverage: 1.1.57 | preceding_needs_history | Equal surfaces after the loss of u or m give different views for ordinary preceding operations.
-- coverage: 1.1.58 | kau_stah | The elided a in staḥ does not trigger a word-final change of au in kau.
-- coverage: 1.1.59 | copy_agreement | Equivalence of temporary restoration and deferred editing for one vowel before a vowel-initial copy trigger.
-- coverage: 1.1.60 | lopa_needs_history | Nonappearance after a nonempty source is indistinguishable from vacancy by surface output alone.

end Panini.Batch.B003
