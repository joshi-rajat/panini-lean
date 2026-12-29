import Panini.Batch.B009
import Panini.Batch.B029
import Panini.Batch.B031
import Panini.Batch.B034
import Panini.Batch.B051
import Panini.Batch.B062
import Panini.Batch.B148
import Panini.Batch.B153
import Panini.Batch.B156
import Panini.Batch.B159
import Panini.Batch.B161
import Panini.Batch.B165
import Panini.Batch.B166
import Panini.Batch.B168
import Panini.Batch.B170
import Panini.Batch.B186
import Panini.Batch.B199
import Panini.Derivation.KitOptions
import Panini.Derivation.RootChange
import Panini.Derivation.Tense
import Panini.Grammar.Paradigm
import Panini.Grammar.VowelJunction

/-!
# From the substitute to the word

We follow the Kāśikā and the Nyāsa on 2.4.34–46, with the limits stated
separately at each operation. The outputs are unaccented spellings at pause.
A missing branch excludes a particular derivation in this fragment.
Other words in the same grammatical slot may still be available.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.34.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.35.htm
-/

namespace Panini.Derivation.StemReplacements

open Batch Grammar

def row : B029.Case → B063.Case
  | .nom => .nom | .acc => .acc | .ins => .instr | .dat => .dat
  | .abl => .abl | .gen => .gen | .loc => .loc

def count : B029.Number → B063.Count
  | .sg => .sg | .du => .du | .pl => .pl

/-- Only the masculine ena branch. The selected six cells share the
ordinary short-a endings. We never extend that assumption to the whole
pronoun paradigm. Both the stem and its prescribed accent are checked. -/
def ena (a b : B029.Mention) (p : B029.Pronoun) (c : B029.Case) (n : B029.Number) :
    List String :=
  if B029.anaphora (some a) b p (.sup c n) = some ⟨"ena", .anudatta, .unchanged⟩
  then Paradigm.forms "en" .masc (row c) (count n) else []

def enaCells : B029.Case → B029.Number → List String
  | .acc, .sg => ["enam"]
  | .acc, .du => ["enau"]
  | .acc, .pl => ["enān"]
  | .ins, .sg => ["enena"]
  | .gen, .du | .loc, .du => ["enayoḥ"]
  | _, _ => []

-- coverage: 2.4.34 | ena_forms | Both masculine demonstratives produce exactly the six indicated ena cells on the same referent with a different predicate.
-- connects: Panini.Batch.B029 | Panini.Grammar.Paradigm | ena_forms | Renewed reference and case control the thematic inflection of the ena replacement.
theorem ena_forms (a b : B029.Mention) (p : B029.Pronoun) (c : B029.Case) (n : B029.Number) :
    ena a b p c n =
      if a.refId = b.refId ∧ a.predId ≠ b.predId then enaCells c n else [] := by
  unfold ena
  simp only [B029.enaSlots]
  by_cases h : a.refId = b.refId ∧ a.predId ≠ b.predId
  · simp only [if_pos h, and_iff_right h]
    cases c <;> cases n <;> decide
  · simp [h]

theorem enayoh_inverse (a b : B029.Mention) (p : B029.Pronoun)
    (c : B029.Case) (n : B029.Number) :
    "enayoḥ" ∈ ena a b p c n ↔
      (a.refId = b.refId ∧ a.predId ≠ b.predId) ∧ (c = .gen ∨ c = .loc) ∧ n = .du := by
  rw [ena_forms]
  split
  · rename_i h
    rw [and_iff_right h]
    cases c <;> cases n <;> decide
  · rename_i h
    simp [h]

example : ena ⟨0, 1⟩ ⟨0, 2⟩ .etad .acc .sg = ["enam"] ∧
    ena ⟨0, 1⟩ ⟨1, 2⟩ .etad .acc .sg = [] ∧
    ena ⟨0, 1⟩ ⟨0, 1⟩ .idam .ins .sg = [] := by decide

/-! ## Ordinary action nouns from ad

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.38.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.60.htm

The affix is chosen independently of the substitute. The markers of
ghañ and ṇa license the same grade, although their bases differ.
The spelling conversion below is restricted to the segments used here.
-/

def spell (xs : List Char) : String :=
  String.join (xs.map fun c => match c with
    | 'G' => "gh" | 'D' => "dh" | 'A' => "ā" | 'z' => "ṣ"
    | x => String.singleton x)

def encode : List Char → List Char
  | 'g' :: 'h' :: t => 'G' :: encode t
  | 'd' :: 'h' :: t => 'D' :: encode t
  | 'ā' :: t => 'A' :: encode t
  | c :: t => c :: encode t
  | [] => []

def slp (s : String) := encode s.toList

structure Noun where
  suffix : B051.Affix
  base : String
  graded : String
  deriving Repr, DecidableEq

def nominalSpec : B051.Affix → Option (B029.Trigger × B170.Marker)
  | .ghan => some (.ghan, .nyit)
  | .ap => some (.ap, .plain)
  | .na => some (.deriv ["a"] ["ṇ"], .nit)
  | _ => none

def nouns (p : B051.Preverb) : List Noun :=
  (B051.choices .ad p .ordinary).flatMap fun aff =>
    match nominalSpec aff with
    | none => []
    | some (t, m) =>
      (B029.bases B029.prose .ad t).map fun b =>
        ⟨aff, b, spell (B170.strengthen (.ordinary m) (slp b))⟩

-- coverage: 2.4.38 | noun_agreement | Affix selection for ad feeds ghas before ap or ghañ, with ad retained before ṇa.
-- coverage: 3.3.59 | noun_agreement | Every supplied single preverb permits the ap route to ghasa, bare ad gives ghāsa.
-- coverage: 3.3.60 | noun_agreement | Only ni adds the ṇa route with unchanged ad and strengthened āda.
-- coverage: 7.2.116 | noun_agreement | Penultimate a lengthens with both nasal markers on their distinct substituted or retained bases.
-- connects: Panini.Batch.B051 | Panini.Batch.B029 | noun_agreement | Choose action noun suffixes before computing their stem replacements.
-- connects: Panini.Batch.B029 | Panini.Batch.B170 | noun_agreement | The selected root enters the nasal marker grade calculation, recovering the action noun stems.
theorem noun_agreement (p : B051.Preverb) :
    (nouns p).map (fun x => x.graded ++ "a") = B051.stems .ad p .ordinary ∧
    (⟨.ap, "ghas", "ghas"⟩ ∈ nouns p ↔ p ≠ .bare) ∧
    (⟨.ghan, "ghas", "ghās"⟩ ∈ nouns p ↔ p = .bare) ∧
    (⟨.na, "ad", "ād"⟩ ∈ nouns p ↔ p = .ni) := by
  cases p <;> decide

/-- Realize only bare, pra and ni. The internal junction ni + ād is
the only vowel contact in this subdomain. Other preverbs, including
the catch-all category, retain their analysis in nouns. -/
def attach (p : B051.Preverb) (g : String) : List String :=
  match p with
  | .bare => [g]
  | .pra => ["pra" ++ g]
  | .ni =>
    match g.toList with
    | 'ā' :: t => (VowelJunction.primary .internal .i .aa).map (·.surface "n" (String.mk t))
    | _ => ["ni" ++ g]
  | _ => []

def nounForms (p : B051.Preverb) (c : B063.Case) (n : B063.Count) : List String :=
  (nouns p).flatMap fun x =>
    (attach p x.graded).flatMap fun g => Paradigm.forms g .masc c n

-- connects: Panini.Grammar.VowelJunction | Panini.Grammar.Paradigm | ni_paths | Actual vowel contact and ordinary inflection yield both ni forms in every supported masculine case and count.
theorem ni_paths (c : B063.Case) (n : B063.Count) :
    nounForms .ni c n =
      Paradigm.forms "nighas" .masc c n ++ Paradigm.forms "nyād" .masc c n := by
  simp [nounForms, show nouns .ni = [⟨.ap, "ghas", "ghas"⟩, ⟨.na, "ad", "ād"⟩] by decide,
    show attach .ni "ghas" = ["nighas"] by decide, show attach .ni "ād" = ["nyād"] by decide]

example : nounForms .bare .nom .sg = ["ghāsaḥ"] ∧
    nounForms .pra .nom .sg = ["praghasaḥ"] ∧
    nounForms .ni .nom .sg = ["nighasaḥ", "nyādaḥ"] ∧
    "nighāsaḥ" ∉ nounForms .ni .nom .sg := by decide

/-! ## Prior action, t-initial kṛt and a Vedic compound

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.36.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.39.htm

For 2.4.36 assume an independently licensed nonexceptional formation.
For 2.4.39 follow the Nyāsa's explanation of the Vedic s-loss as a
special varṇalopa. In particular the s of ghas is never tagged as sic.
The citation used here numbers the samāna rule 6.3.83 and the jaś and
jhar rules 8.4.52 and 8.4.64. The comments below use the project text.
-/

/-- Compute the lyap branch alone, for a licensed prior-action compound.
The root-final consonant makes further vowel joining unnecessary. -/
def lyap (left : Option B161.First) : List String :=
  (B161.absolutiveChoices .ordinary left "ktvā").flatMap fun s =>
    if s = "lyap" then (B029.bases B029.prose .ad .lyap).map (· ++ "ya")
    else []

-- coverage: 7.1.37 | lyap_iff | The ordinary ktvā to lyap route is absent without a first member or after negation.
-- coverage: 2.4.36 | lyap_iff | Selection of lyap triggers jagdh in ad and produces the right member jagdhya.
-- connects: Panini.Batch.B161 | Panini.Batch.B029 | lyap_iff | The absolutive suffix determined by the first member feeds root substitution.
theorem lyap_iff (left : Option B161.First) :
    lyap left = if left ≠ none ∧ left ≠ some .negation then ["jagdhya"] else [] := by
  cases left with
  | none => decide
  | some x => cases x <;> decide

example : (lyap (some .pra)).map ("pra" ++ ·) = ["prajagdhya"] ∧
    lyap (some .negation) = [] := by decide

/-- SLP1 at the two local dental junctions. Retain both the long
cluster and its contracted reading from the optional jhar rule. -/
def dentals (r tail : List Char) : List String :=
  match r.reverse with
  | [] => []
  | last :: rest =>
    let j := B187.dentalDh (B187.verb (String.mk r)) ⟨rest.reverse, last, 't' :: tail⟩
    match j.lead, j.last, j.right with
    | ['j', 'a', 'g'], 'D', 'D' :: t =>
      (B200.clusterChoices .g (B200.before .dental true true .dh) .dh).filterMap fun xs =>
        match xs with
        | [.g, .d, .dh] => some ("jagddh" ++ String.mk t)
        | [.g, .dh] => some ("jagdh" ++ String.mk t)
        | _ => none
    | [], 'G', 'D' :: t =>
      if B200.before .velar true true .dh = .g then ["gdh" ++ String.mk t] else []
    | _, _, _ => []

/-- For a grammatical use of the two-token suffix interface, tail is
one sound, such as a of kta or i of ktin. The preservation theorem
extends to arbitrary text at that position. -/
def tKit (tail : String) (marks : List String) : List String :=
  (B029.bases B029.prose .ad (.deriv ["t", tail] marks)).flatMap fun b =>
    dentals (slp b) tail.toList

-- coverage: 8.2.40 | dental_paths | The t of t-initial kit material becomes dh after the final aspirate of jagdh.
-- coverage: 8.4.53 | dental_paths | The two dental aspirates yield d followed by dh before cluster loss.
-- coverage: 8.4.65 | dental_paths | The d following g may be lost before homorganic dh, preserving the rest of the suffix.
-- connects: Panini.Batch.B029 | Panini.Batch.B187 | dental_paths | Only the kit route of the sampled derivational affix feeds this aspirate junction.
-- connects: Panini.Batch.B187 | Panini.Batch.B200 | dental_paths | Dental replacement feeds voicing and optional jhar loss on the same consonant group.
theorem dental_paths (tail : String) (marks : List String) (h : "ś" ∉ marks) :
    tKit tail marks =
      if "k" ∈ marks then ["jagddh" ++ tail, "jagdh" ++ tail] else [] := by
  by_cases k : "k" ∈ marks
  · have step : B029.bases B029.prose .ad (.deriv ["t", tail] marks) = ["jagdh"] := by
      simp [B029.bases, B029.Trigger.ardha, B029.prose, B029.derivedAd, h, k]
    rw [tKit, step, if_pos k]
    rfl
  · have step : B029.bases B029.prose .ad (.deriv ["t", tail] marks) = ["ad"] := by
      simp [B029.bases, B029.Trigger.ardha, B029.prose, B029.derivedAd, h, k]
    rw [tKit, step, if_neg k]
    rfl

example : "jagdhaḥ" ∈ (tKit "a" ["k"]).flatMap (fun x =>
    Paradigm.forms (String.mk x.toList.dropLast) .masc .nom .sg) ∧
    tKit "a" [] = [] ∧ tKit "a" ["k", "ś"] = [] := by decide

/-- Right member under samāna. In the Vedic path only, select the
attested Gs + ti → G + ti junction before the dental operation. -/
def ktinMember (reg : B029.Register) : List String :=
  (B029.bases ⟨reg, some "samāna"⟩ .ad B029.ktin).flatMap fun b =>
    (B156.stems (.root "" (String.mk (slp b))) ⟨'t', "i", .kit, false⟩
      (reg == .vedic)).flatMap fun s =>
        let r := if reg = .vedic ∧ s = "Gs" then ['G'] else s.toList
        dentals r ['i']

def sameMeal (reg : B029.Register) : List String :=
  (ktinMember reg).flatMap fun s =>
    (B148.samanaLeft (.bare (if reg = .vedic then .vedic else .ordinary)) s).map (· ++ s)

-- coverage: 2.4.39 | sagdhi_iff | The one attested samāna plus ad plus ktin path selects ghas in Vedic, with special s loss explicitly supplied.
-- coverage: 6.4.100 | sagdhi_iff | In this formation kit with consonant onset feeds medial deletion in Vedic ghas.
-- coverage: 6.3.84 | sagdhi_iff | The resulting gdhi member licenses sa for samāna in the Vedic reading.
-- connects: Panini.Batch.B029 | Panini.Batch.B156 | sagdhi_iff | Vedic replacement of ad supplies the ghas required for medial loss.
-- connects: Panini.Batch.B156 | Panini.Batch.B148 | sagdhi_iff | Carry the same register through the right member and the samāna operation.
theorem sagdhi_iff (reg : B029.Register) :
    ("sagdhi" ∈ sameMeal reg ↔ reg = .vedic) ∧
    ("jagdhi" ∈ ktinMember reg ↔ reg = .ordinary) ∧
    "sajagdhi" ∉ sameMeal reg ∧ "samānagdhi" ∉ sameMeal reg := by
  cases reg <;> decide

example : sameMeal .vedic = ["sagdhi"] ∧
    sameMeal .ordinary = ["samānajagddhi", "samānajagdhi"] := by decide

/-! ## Two optional liṭ substitutions, one common third-person grid

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.40.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.41.htm

For ad we supply the reduplicated ād of the retained root and the
reduplicative syllable ja of ghas. See the discussion of the weak forms
and the retained singular āda in the Bālamanoramā on 2.4.40. For veñ
reuse the full paths of RootChange. The pairs retain the chosen base,
allowing us to count distinct paths per replacement.
-/

def isKit (b : String) (n : B063.Count) : Bool :=
  B004.asK [.root ⟨slp b, false⟩] (Perfect.input n)

/-- Only the resulting ghas or ghs clusters are admitted. The source
of the s is retained even though the spelling of the root changed. -/
def perfectGhas (n : B063.Count) : Option String := do
  let e := Perfect.ending n
  let k := isKit "ghas" n
  let r := B155.lopa .ordinary [] (slp "ghas") e.text.toList (if k then .kit else .unmarked)
  let m := if e.leftIt = "ṇ" then B170.Marker.nit else .plain
  match B170.strengthen (.ordinary m) r with
  | ['G', 's'] =>
    guard (B194.internal .substitutedGhas [.sound .gh] [] = .replace)
    guard (B200.before .velar true true .«ṣ» = .k)
    return "jakṣ"
  | ['G', 'A', 's'] =>
    guard (B194.internal .substitutedGhas [.longA] [] = .retain)
    return "jaghās"
  | _ => none

-- coverage: 1.2.5 | weak_ghas | For substituted ghas the non-pit third-person dual and plural of liṭ are kit.
-- coverage: 6.4.98 | weak_ghas | Vowel-initial kit perfect endings expose gh immediately before s in the two weak slots.
-- coverage: 8.3.60 | weak_ghas | Only the weak cluster brings substituted ghas under the velar trigger for ṣ.
-- coverage: 8.4.55 | weak_ghas | The exposed velar devoices before ṣ, yielding the cluster kṣ.
-- connects: Panini.Grammar.Perfect | Panini.Batch.B155 | weak_ghas | The actual perfect affix and inherited marker determine penultimate loss.
-- connects: Panini.Batch.B194 | Panini.Batch.B200 | weak_ghas | Retroflex s of substituted ghas gives the context for the final velar change.
theorem weak_ghas (n : B063.Count) :
    (isKit "ghas" n = true ↔ n ≠ .sg) ∧
    perfectGhas n = some (if n = .sg then "jaghās" else "jakṣ") := by
  cases n <;> decide

def eatLit (n : B063.Count) : List (String × String) :=
  if Perfect.classes n = [.ardhadhatuka] then
    (B029.bases B029.prose .ad .lit).filterMap fun b => do
      let stem ← if b = "ad" then some "ād"
        else if b = "ghas" then perfectGhas n else none
      let w ← Perfect.atPause (stem ++ (Perfect.ending n).text).toList
      return (b, w)
  else []

def weaveLit (n : B063.Count) : List (String × String) :=
  (RootChange.derive .weave n).map fun x => (x.route.raw, x.surface)

-- coverage: 2.4.40 | eat_results | In third-person active liṭ both ad and ghas survive with distinct inflected outputs in each number.
-- connects: Panini.Batch.B029 | Panini.Grammar.Perfect | eat_results | Two stem paths independently receive the same personal perfect ending and pause treatment.
theorem eat_results (n : B063.Count) :
    eatLit n = match n with
      | .sg => [("ad", "āda"), ("ghas", "jaghāsa")]
      | .du => [("ad", "ādatuḥ"), ("ghas", "jakṣatuḥ")]
      | .pl => [("ad", "āduḥ"), ("ghas", "jakṣuḥ")] := by
  cases n <;> decide

def surfaces (b : String) (xs : List (String × String)) :=
  (xs.filter (·.1 == b)).map Prod.snd

-- coverage: 2.4.41 | option_counts | Both ad and veñ have two base options, but only the substituted vay path splits again in weak personal slots.
-- connects: Panini.Derivation.RootChange | Panini.Batch.B029 | option_counts | Trace both optional liṭ derivations to the number of distinct forms per original and substituted base.
theorem option_counts (n : B063.Count) :
    (eatLit n).map Prod.fst = B029.bases B029.prose .ad .lit ∧
    ((weaveLit n).map Prod.fst).eraseDups = B029.bases B029.prose .ven .lit ∧
    (surfaces "ve" (weaveLit n)).length = 1 ∧
    (surfaces "vay" (weaveLit n)).length = (if n = .sg then 1 else 2) ∧
    ((eatLit n ++ weaveLit n).map Prod.snd).Nodup := by
  cases n <;> decide

example : surfaces "vay" (weaveLit .du) = ["ūyatuḥ", "ūvatuḥ"] ∧
    "jaghāsatuḥ" ∉ surfaces "ghas" (eatLit .du) := by decide

/-! ## Three active aorists and the causative contrast

We use unprefixed third person and positive past augment a. Where
a final t is printed the voiceless reading is selected throughout.
The aorist meaning and causative intention are supplied independently.
For iṇ the gā path below is limited to motion. The distinction of
motion and informing is tested at ṇic, with prati in the cited
informing example.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.37.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.45.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.110.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.46.htm
-/

def secCount : B063.Count → B062.Number
  | .sg => .sg | .du => .du | .pl => .pl

/-- Restricted to the third-person endings used below. The fallback
marks out-of-domain phonemes and never occurs in a proved form. -/
def sounds : B062.Sounds → List Char :=
  List.map fun x => match x with
    | .t => 't' | .aa => 'A' | .m => 'm' | .jh => 'J' | .y => 'y'
    | .s => 's' | .i => 'i' | .a => 'a' | _ => '?'

def secondary (n : B063.Count) := sounds (B062.secondary .para .prathama (secCount n))

def personal (o : B063.Origin) (n : B063.Count) : List Char :=
  match B063.substitute .others o ⟨.parasmai, .third, n⟩ with
  | .jus => ['u', 's']
  | .original _ => secondary n

def atRest (ws : List String) : List String :=
  ws.filterMap fun w => Perfect.atPause w.toList

/-- Supply the ḷ marker of the replacement in 2.4.37, independently
of the spelling of ghas. Apply the aṅ exception to medial deletion.
A bare jh in the plural becomes ant. The a + ant junction reduces to
ant before loss of the last consonant of the final cluster. -/
def adAorist (n : B063.Count) : List String :=
  let e := match n with
    | .sg => B034.Ending.tip | .du => .tas | .pl => .jhi
  (B029.bases B029.prose .ad (.lun .parasmai)).flatMap fun b =>
    if b = "ghas" ∧ (B034.groupAng .ldit e).applyTo .ang [.sic] = [.ang] then
      let host := B155.lopa .ordinary ['a'] (slp b) ['a'] .ang
      match B159.jhEdit (.simple (host ++ ['a'])) (secondary n) with
      | ['a', 'n', 't'] =>
        if B186.padaLopa [.basic .a, .basic .n, .basic .t] = [.basic .a, .basic .n]
        then B127.realize (spell host) (.internal .short) (.plain .a) "n" else []
      | ending => [spell host ++ "a" ++ spell ending]
    else []

-- coverage: 2.4.37 | ad_aorist | The active aorist of ad receives ghas and retains its medial a in all three third-person forms.
-- coverage: 3.1.55 | ad_aorist | Supplying the ḷ of the ghas replacement forces aṅ over sic in these parasmaipada slots.
-- connects: Panini.Batch.B029 | Panini.Batch.B034 | ad_aorist | Carry the identity of the aorist substitute to the ḷ-it class of cli replacements.
-- connects: Panini.Batch.B155 | Panini.Batch.B159 | ad_aorist | The aṅ exception preserves the medial vowel before the plural jh operation.
theorem ad_aorist (n : B063.Count) :
    adAorist n = [match n with | .sg => "aghasat" | .du => "aghasatām" | .pl => "aghasan"] ∧
    "aghsan" ∉ adAorist n := by
  cases n <;> decide

def goAorist (n : B063.Count) : List String :=
  let m := match n with | .sg => B031.Num.sg | .du => .du | .pl => .pl
  atRest ((B029.bases B029.prose (.inRoot .motion) (.lun .parasmai)).flatMap fun b =>
    if b = "gā" ∧ B031.sic .gaFromI ⟨.parasmai, .third, m⟩ = [.luk] then
      match personal (.lung b .luk) n with
      | ['u', 's'] => B127.realize ("a" ++ String.mk b.toList.dropLast) (.internal .long) .us "s"
      | ending => ["a" ++ b ++ spell ending]
    else [])

-- coverage: 2.4.45 | go_aorist | Motion iṇ supplies gā before the three active third-person aorist endings.
-- coverage: 2.4.77 | go_aorist | The history gā from iṇ forces sic deletion before the selected active endings.
-- coverage: 3.4.110 | go_aorist | The exposed ā after sic-luk selects jus in the plural only.
-- coverage: 6.1.96 | go_aorist | The us of jus after gā takes the internal u reading and leads to aguḥ.
-- connects: Panini.Batch.B029 | Panini.Batch.B031 | go_aorist | Select gā from motion iṇ, then require the corresponding sic loss.
-- connects: Panini.Batch.B063 | Panini.Batch.B127 | go_aorist | After deletion of sic the jus replacement enters the internal ā plus us junction.
theorem go_aorist (n : B063.Count) :
    goAorist n = [match n with | .sg => "agāt" | .du => "agātām" | .pl => "aguḥ"] ∧
    "agoḥ" ∉ goAorist n ∧ "agāsuḥ" ∉ goAorist n := by
  cases n <;> decide

/-- The Nyāsa on 2.4.46 takes the substituted gam as mit. Its graded
upadhā shortens again. For retained i the vṛddhi ai expands before
the i of ṇic. The result here still lacks that suffix vowel. -/
def beforeNi (s : B029.Sense) : List String :=
  (B029.bases B029.prose (.inRoot s) .nic).flatMap fun b =>
    match B170.strengthen (.ordinary .nit) (slp b) with
    | ['g', v, 'm'] => (B155.niLengths ['g'] v 'm' true .usual).map spell
    | ['E'] => (VowelJunction.primary .internal .ai .i).map
        fun q => String.mk (q.surface "" "").toList.dropLast
    | _ => []

/-- Supply śap in the active present. Form the common inflected
ending by guṇa of the i of ṇic, expansion before a, and the
thematic a + anti contact in the plural. -/
def afterNi (n : B063.Count) : List String :=
  let e := B159.jhEdit (.simple ['a']) (sounds (B062.raw .para .prathama (secCount n)))
  if B175.regular ['i'] .simple B175.sap = ['e'] then
    (VowelJunction.primary .internal .e .a).flatMap fun q =>
      match e with
      | 'a' :: rest => B127.realize (String.mk (q.surface "" "").toList.dropLast)
          (.internal .short) (.plain .a) (spell rest)
      | _ => [q.surface "" (spell e)]
  else []

def causative (s : B029.Sense) (n : B063.Count) : List String :=
  (beforeNi s).flatMap fun b =>
    let stems : List String := match s, b.toList with
      | .informing, 'ā' :: t =>
        (VowelJunction.primary .internal .i .aa).map (fun q => q.surface "prat" (String.mk t))
      | .motion, _ => [b]
      | _, _ => []
    atRest (stems.flatMap fun w => (afterNi n).map (w ++ ·))

-- coverage: 2.4.46 | causative_sense | Compare the cited motion and prati-informing uses of iṇ through all three third-person active present forms.
-- coverage: 6.4.92 | causative_sense | Given the lexical mit status of gam the long grade before ṇic shortens again.
-- connects: Panini.Batch.B029 | Panini.Batch.B155 | causative_sense | Substituted gam and retained i follow different length paths before the same ṇic vowel.
-- connects: Panini.Batch.B170 | Panini.Grammar.VowelJunction | causative_sense | The vṛddhi of i is expanded at ṇic, and the result joined with prati.
theorem causative_sense (s : B029.Sense) (n : B063.Count) :
    (beforeNi s = ["gam"] ↔ s = .motion) ∧
    causative s n = [(if s = .motion then "gam" else "pratyāy") ++
      (match n with | .sg => "ayati" | .du => "ayataḥ" | .pl => "ayanti")] := by
  cases s <;> cases n <;> decide

/-! ## han in liṅ

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.42.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.48.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.79.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.29.htm

Here only the liṅ projection of a licensed context is requested. The
imperative alternative to the blessing stays in Tense.select. We assume
the ordinary direct adādi construction of han in the potential. Treat
the adjacent s of yāsuṭ and suṭ before t as one written s in the
benedictive. This is a supplied normalization before final cluster loss.
-/

def lingOrigin : B062.Sense → B063.Origin
  | .potential => .ling .injunction
  | .benediction => .ling .blessing

def lingTrigger : B062.Sense → B029.Trigger
  | .potential => .lin .injunction .parasmai
  | .benediction => .lin .blessing .parasmai

def lingArdha (s : B062.Sense) (n : B063.Count) : Bool :=
  decide (B063.classes .ordinary
    (B063.personal .others (lingOrigin s) (Tense.slot n)) = [.ardhadhatuka])

def hanStems (s : B062.Sense) (n : B063.Count) : List String :=
  (B029.bases B029.prose .han (lingTrigger s)).map fun b =>
    if lingArdha s n then spell (B153.loseA (slp b)) else b

def afterLing (s : B062.Sense) (n : B063.Count) : List Char :=
  let e := B062.ling s .para .prathama (secCount n)
  let raw := sounds e.augment ++
    if Tense.lingEnd n s = .jus then ['u', 's'] else sounds e.body
  B168.firstPass (if lingArdha s n then .benedictive else .optative) raw

def writeLing (stem : String) : List Char → List String
  | ['y', 'A', 's', 's', 't'] =>
    if B186.clusterLopa [.«ā», .basic .s, .basic .t] .padaEnd = [.«ā», .basic .t]
    then [stem ++ "yāt"] else []
  | ['y', 'A', 's', 's', 't', 'A', 'm'] => [stem ++ "yāstām"]
  | ['y', 'A', 'u', 's'] => B127.realize (stem ++ "y") (.internal .long) .us "s"
  | tail => [stem ++ spell tail]

def hanLing (s : B062.Sense) (n : B063.Count) : List String :=
  atRest ((hanStems s n).flatMap fun b => writeLing b (afterLing s n))

-- coverage: 2.4.35 | scope | The two liṅ senses agree with independently assigned affix classes after personal substitution, only the blessing admits vadha.
-- coverage: 2.4.42 | scope | In the active third person han becomes vadha precisely on the blessing path, then loses final a.
-- coverage: 6.4.48 | scope | A real final a of vadha is removed at the ārdhadhātuka boundary, leaving the consonant-final vadh.
-- coverage: 3.4.116 | scope | Even with jus the liṅ ending receives the ārdhadhātuka class exactly in the blessing.
-- connects: Panini.Batch.B029 | Panini.Batch.B063 | scope | The independent affix class calculation matches the scope of the han substitution.
-- connects: Panini.Batch.B029 | Panini.Batch.B153 | scope | Preserve the vowel-final substitute until the a-loss step.
theorem scope (s : B062.Sense) (n : B063.Count) :
    (lingTrigger s).ardha = lingArdha s n ∧
    (lingArdha s n = true ↔ s = .benediction) ∧
    (B029.bases B029.prose .han (lingTrigger s) = ["vadha"] ↔ s = .benediction) ∧
    hanStems s n = [if s = .benediction then "vadh" else "han"] := by
  cases s <;> cases n <;> decide

def blessingWord : B063.Count → String
  | .sg => "vadhyāt" | .du => "vadhyāstām" | .pl => "vadhyāsuḥ"

def wishWord : B063.Count → String
  | .sg => "hanyāt" | .du => "hanyātām" | .pl => "hanyuḥ"

-- coverage: 7.2.79 | ling_paths | Nonfinal s loss on the ordinary liṅ route contrasts with benedictive retention, visible in dual and plural.
-- connects: Panini.Batch.B062 | Panini.Batch.B168 | ling_paths | Form the augmented suffix before comparing its s treatment in the two readings.
-- connects: Panini.Batch.B168 | Panini.Batch.B127 | ling_paths | Loss of s exposes ā to the us junction only in the regular optative third plural.
theorem ling_paths (n : B063.Count) :
    hanLing .potential n = [wishWord n] ∧ hanLing .benediction n = [blessingWord n] ∧
    wishWord n ≠ blessingWord n := by
  cases n <;> decide

def fromContext (c : Tense.Context) (n : B063.Count) : List String :=
  (Tense.select c).flatMap fun
    | .ling s => hanLing s n
    | _ => []

-- coverage: 3.3.173 | blessing_iff | In the clausal blessing frame, exactly a desired unfulfilled goal yields the indicated liṅ form of han.
-- connects: Panini.Derivation.Tense | Panini.Batch.B029 | blessing_iff | A semantic licensing test supplies the sense of liṅ, hence the base and inflected word.
theorem blessing_iff (wanted attained : List Nat) (g : Nat) (n : B063.Count) :
    fromContext (.blessing wanted attained g) n =
      (if g ∈ wanted ∧ g ∉ attained then [blessingWord n] else []) ∧
    fromContext (.request []) n = [wishWord n] := by
  constructor
  · simp only [fromContext, Tense.select, B057.benediction]
    split <;> simp [Tense.finite, Tense.fromMood, (ling_paths n).2.1]
  · cases n <;> decide

example : fromContext (.blessing [5, 6] [6] 5) .du = ["vadhyāstām"] ∧
    fromContext (.blessing [5, 6] [6] 6) .du = [] ∧
    "vadhyāt" ∉ fromContext (.request []) .sg := by decide

/-! ## han in luṅ

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.43.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.44.htm
* https://www.ashtadhyayi.com/dhatu/2.2
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.28.htm

Use sic with vadha and with the retained middle han. We adopt the
dhātu table's short i in active dual avadhiṣṭām. The online Kāśikā
transcript at 2.4.43 has long ī there. Only singular tip gives a sole
consonant here and therefore īṭ.

As in the explanation of 2.4.42–43, retain the pre-deletion status of
vadha when counting vowels and deciding whether to treat the stem as
consonant-final. No independent grade of the apparent vadh. Supply
the citation features of han. The middle sample includes just āṅ and
a nonreciprocal agent, and takes the middle plural at for jh after
sic as given in the Nyāsa on 2.4.44.
-/

def middleSlot (n : B063.Count) : B009.Slot :=
  ⟨.prathama, match n with | .sg => .singular | .du => .dual | .pl => .plural⟩

def sicTail (p : B029.Pada) (n : B063.Count) : List Char :=
  match p with
  | .parasmai => personal (.lung "vadha" .audible) n
  | .atmane =>
    match sounds (B062.secondary .atma .prathama (secCount n)) with
    | ['J', 'a'] => ['a', 't', 'a']
    | xs => xs

def needsIt (b : String) : Bool :=
  !B165.lexicalBar (B165.root (String.mk (slp b)) .unmarked (b == "han")) &&
    B166.usualIt .ardha ["s"] == .i

/-- The count of vowels is read on the citation before deletion.
We supply low accent for han and use the default iṭ rule for vadha. -/
theorem citation_contrast :
    needsIt "han" = false ∧ needsIt "vadha" = true ∧
    B165.eka (B165.root "vaDa") = false ∧
    B165.eka (B165.root (String.mk (B153.loseA "vaDa".toList))) = true := by decide

def augment (p : B029.Pada) (b : String) : String :=
  let r := slp b
  let xs := (B154.augment .ordinary false .lun (r.headD 'a') r.tail).1
  spell (if p = .atmane then KitOptions.withPreverb .han xs else xs)

/-- iṭ is external to the aṅga. On the singular active path sic
disappears between the two augments. Elsewhere the surviving s after
iṭ takes ṣ and a following dental t assimilates. -/
def augmentedSic (r : List Char) (e : List Char) : List String :=
  let joined := match e with
    | [] => []
    | c :: t => B175.endings (r ++ ['i','s']) .sic .ordinary .usual
        {kind := .sarvaTin, first := c, rest := t}
  joined.flatMap fun a =>
    match a.text with
    | ['I', 't'] =>
      if B186.realizeS (.it []) .sic (.iit [.basic .t]) =
          [.basic .i, .«ī», .basic .t] then
        (VowelJunction.primary .internal .i .ii).map (fun q => q.surface "" "t")
      else []
    | ys =>
      if B194.internal .affix [.sound .i] [] = .replace then
        match ys with
        | 't' :: rest =>
          if B199.contact .internal .retroflex .sib .dental (.stop .first) = (.«ṣ», .«ṭ»)
          then ["iṣṭ" ++ spell rest] else []
        | _ => ["iṣ" ++ spell ys]
      else []

def retainedSic (b : String) (e : List Char) : List String :=
  let k := (B005.finite B005.han .sic true .s .other).2 = .kit
  (B152.finalNasal b (.other 's' (if k then .kit else .neither))).map fun stem =>
    let next : B186.Phone := match e.head? with
      | some 't' => .basic .t | some 'A' => .«ā» | _ => .basic .a
    let erase := B186.neighbors (KitOptions.leftOfSic .zero (slp stem)) (.suffix next [])
    augment .atmane stem ++ (if erase then "" else "s") ++ spell e

def hanAorist (p : B029.Pada) (n : B063.Count) : List (String × String) :=
  (B029.bases B029.prose .han (.lun p)).flatMap fun b =>
    let e := sicTail p n
    let ws := if needsIt b then
        let r := B153.loseA (slp b)
        (augmentedSic r e).map (augment p (spell r) ++ ·)
      else if p = .atmane ∧ b = "han" then retainedSic b e else []
    (atRest ws).map (b, ·)

def activePast : B063.Count → String
  | .sg => "avadhīt" | .du => "avadhiṣṭām" | .pl => "avadhiṣuḥ"

def middlePast : B063.Count → String
  | .sg => "āhata" | .du => "āhasātām" | .pl => "āhasata"

def middleAlternate : B063.Count → String
  | .sg => "āvadhiṣṭa" | .du => "āvadhiṣātām" | .pl => "āvadhiṣata"

-- coverage: 2.4.43 | active_past | All three active third-person slots force vadha with an iṭ path sensitive to the following ending.
-- coverage: 7.3.96 | active_past | Only the active third singular has one consonant after sic and so receives īṭ.
-- coverage: 8.2.28 | active_past | Deletion of sic between iṭ and īṭ allows merger of the adjacent vowels in avadhīt.
-- connects: Panini.Batch.B029 | Panini.Batch.B165 | active_past | Original vowel count of the substituted base matters to licensing the iṭ path.
-- connects: Panini.Batch.B175 | Panini.Batch.B186 | active_past | The ending calculation supplies īṭ to the sic deletion step.
theorem active_past (n : B063.Count) :
    hanAorist .parasmai n = [("vadha", activePast n)] ∧
    ("han", middlePast n) ∉ hanAorist .parasmai n := by
  cases n <;> decide

-- coverage: 2.4.44 | middle_past | The intransitive āṅ example offers two distinct middle aorists per third-person number, preserving both root histories.
-- coverage: 8.2.27 | middle_past | Retained han gives short ha and loses sic before ta, whereas iṭ on the vadha path leaves sic audible.
-- coverage: 8.4.41 | middle_past | The surviving sic after iṭ becomes ṣ and retroflexes t in āvadhiṣṭa.
-- connects: Panini.Batch.B029 | Panini.Batch.B152 | middle_past | Retention of han makes its nasal available to the kit operation, absent on the replacement branch.
-- connects: Panini.Batch.B194 | Panini.Batch.B199 | middle_past | The augmented sic path feeds retroflexion of the following t in āvadhiṣṭa.
theorem middle_past (n : B063.Count) :
    hanAorist .atmane n = [("han", middlePast n), ("vadha", middleAlternate n)] ∧
    middlePast n ≠ middleAlternate n := by
  cases n <;> decide

-- connects: Panini.Derivation.KitOptions | Panini.Batch.B029 | retained_agreement | The independent āṅ plus han singular and dual calculations coincide with just the retained middle path.
theorem retained_agreement (n : B063.Count) (h : n ≠ .pl) :
    surfaces "han" (hanAorist .atmane n) =
      (KitOptions.forms .han (if n = .sg then .sicSg else .sicDu)).map
        (fun w => spell w.toList) := by
  cases n <;> first | contradiction | decide

def licensedMiddle (args : List B009.Argument) (n : B063.Count) : List (String × String) :=
  let f : B009.Frame := {left := [.augment, .upasarga .aa], args := args}
  if B009.plain .han f (middleSlot n) = some (B009.ending (middleSlot n))
  then hanAorist .atmane n else []

-- coverage: 1.3.28 | middle_inverse | For āṅ and nonreciprocal han both middle aorists require absence of a patient argument.
-- connects: Panini.Batch.B009 | Panini.Batch.B029 | middle_inverse | A lexical voice grant gates both substitution branches and every inflected output.
theorem middle_inverse (args : List B009.Argument) (n : B063.Count) (b w : String) :
    (b, w) ∈ licensedMiddle args n ↔ (∀ x, B009.Argument.karman x ∉ args) ∧
      ((b = "han" ∧ w = middlePast n) ∨ (b = "vadha" ∧ w = middleAlternate n)) := by
  simp only [licensedMiddle, (middle_past n).1]
  split <;> rename_i h
  · rw [B009.yam_han .han (Or.inr rfl)] at h
    simp [h.1]
  · rw [B009.yam_han .han (Or.inr rfl)] at h
    have blocked : ¬ (∀ x, B009.Argument.karman x ∉ args) := fun hx => h ⟨hx, rfl⟩
    simp [blocked]

example : licensedMiddle [.karana .other] .sg =
      [("han", "āhata"), ("vadha", "āvadhiṣṭa")] ∧
    licensedMiddle [.karman .other] .sg = [] ∧
    B029.bases B029.prose .han (.lin .blessing .atmane) = ["vadha"] := by decide

end Panini.Derivation.StemReplacements
