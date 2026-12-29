import Std

/-!
# Aṣṭādhyāyī 3.1.62–81. Two decisions before a finite ending

The input is an analysed dhātu in lowercase NFC IAST with its markers removed.
An upasarga is separate. A homonym must be resolved by the caller. In particular
rudh is the root of obstruction, yas is the divādi root of effort, akṣ is
the root of pervasion and kṛ is the kṛñ of 3.1.79. The two operations below
stop before subsequent phonological changes,
accent, augmenting the past stem, or any subsequent loss of affix or ending.
They compute alternatives for a **licensed** reading, not the admissibility
of the reading itself. Only the explicitly named rules and their regular
backdrop are modelled. Further lexical exceptions and Vedic variation are out
of scope. An empty list means that this operation has no jurisdiction.

Numbering follows the project's text. For each number in this passage see
the Kāśikā and Padamañjarī, particularly on 3.1.63–66, in
https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/प्रथमः_पादः
and the individual Kāśikā entries linked below.
-/

namespace Panini.Batch.B035

inductive PastUse where
  | bhava | karma | karmaKartari
  deriving DecidableEq, Repr

inductive StemUse where
  | bhava | karma | kartari
  deriving DecidableEq, Repr

/-- luṅ with the middle singular ta in the specified uses, or a separate
present-system sārvadhātuka position. Other environments are out of scope. -/
inductive Following where
  | lungTa (reading : PastUse)
  | sarva (reading : StemUse)
  | outside
  deriving DecidableEq, Repr

inductive Sense where
  | regret | makingThin | ordinary
  deriving DecidableEq, Repr

/-- Vowel characters. In IAST a final ai or au passes this test via i or u.
The insertion test below also cuts *after* all of ai or au. -/
def vowelChars : List Char := "aāiīuūṛṝḷeo".toList

def endsAc (root : String) : Bool :=
  root.toList.getLast?.any fun c => vowelChars.contains c

theorem endsAc_last (xs : List Char) (x : Char) :
    endsAc (String.mk (xs ++ [x])) = true ↔ x ∈ vowelChars := by
  simp [endsAc]

/-!
## Replacing cli in luṅ

3.1.62–66 assume the ta condition inherited from 3.1.60. In the
karma-kartṛ branch the input already licenses treatment as an object.
The ordinary background is mandatory ciṇ. Among the special cases,
duh has an alternative despite ending in a consonant. The prohibition for
tap also reaches the ordinary readings in the sense of anutāpa.
We leave the competing non-ciṇ derivation to the other aorist rules.
This local calculation presupposes that no further prohibition intervenes,
e.g. it does not cover snu and nam under 3.1.89.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.62.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.64.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.66.htm
-/

inductive CliChoice where
  | cin | other
  deriving DecidableEq, Repr

def cli (root : String) (sense : Sense) : Following → List CliChoice
  | .lungTa use =>
    if root = "tap" ∧ (use = .karmaKartari ∨ sense = .regret) then [.other]
    else if use = .karmaKartari then
      if root = "rudh" then [.other]
      else if endsAc root = true ∨ root = "duh" then [.cin, .other]
      else [.cin]
    else [.cin]
  | _ => []

-- coverage: 3.1.62 | optionalCin_iff | In the licensed karma-kartṛ luṅ ta fragment, identify optional ciṇ by the last sound or the duh exception.
theorem optionalCin_iff (r : String) (s : Sense) :
    cli r s (.lungTa .karmaKartari) = [.cin, .other] ↔
      endsAc r = true ∨ r = "duh" := by
  by_cases ht : r = "tap"
  · subst r
    cases s <;> decide
  by_cases hr : r = "rudh"
  · subst r
    cases s <;> decide
  cases he : endsAc r <;> simp [cli, ht, hr, he]

-- coverage: 3.1.63 | duh_contrast | Consonant-final duh gets both branches only in the object-as-agent reading among the two compared uses.
theorem duh_contrast (s : Sense) :
    endsAc "duh" = false ∧
    cli "duh" s (.lungTa .karmaKartari) = [.cin, .other] ∧
    cli "duh" s (.lungTa .karma) = [.cin] := by
  cases s <;> decide

-- coverage: 3.1.64 | rudh_contrast | Contrast rudh of obstruction in karma-kartṛ with the ordinary passive at luṅ ta.
theorem rudh_contrast (s : Sense) :
    cli "rudh" s (.lungTa .karmaKartari) = [.other] ∧
    cli "rudh" s (.lungTa .karma) = [.cin] := by
  cases s <;> decide

-- coverage: 3.1.65 | tap_prohibition_iff | For tap the luṅ ta prohibition reaches karma-kartṛ and both ordinary uses in the regret sense.
theorem tap_prohibition_iff (s : Sense) (u : PastUse) :
    cli "tap" s (.lungTa u) = [.other] ↔
      u = .karmaKartari ∨ s = .regret := by
  cases s <;> cases u <;> decide

-- coverage: 3.1.66 | plain_cin | Ordinary bhāva and karma at luṅ ta require ciṇ except for the represented tap prohibition.
theorem plain_cin (r : String) (s : Sense) (u : PastUse) (h : u ≠ .karmaKartari) :
    cli r s (.lungTa u) =
      (if r = "tap" ∧ s = .regret then [.other] else [.cin]) := by
  simp [cli, h]

theorem no_cli_in_present (r : String) (s : Sense) (u : StemUse) :
    cli r s (.sarva u) = [] := rfl

example : cli "kṛ" .ordinary (.lungTa .karmaKartari) = [.cin, .other] ∧
    cli "bhid" .ordinary (.lungTa .karmaKartari) = [.cin] ∧
    cli "kṛ" .ordinary .outside = [] := by decide

/-!
## A stem with an inserted vikaraṇa

Only these seven gaṇas are in the regular classifier. The input supplies the
relevant lexical entry, not a guarantee of any particular affix. The named
lexical cases take precedence. Upasargas, if present, are single and stay
outside the result. This part excludes karma-kartṛ and cases requiring later
special provisions such as 3.1.82.

For the scope and the base rule, see the Kāśikā on
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.67.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.68.htm
For śnam placement see the Kāśikā on 1.1.47 and Bālamanoramā on 3.1.78
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.47.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.78.htm
-/

inductive Gana where
  | bhvadi | divadi | svadi | tudadi | rudhadi | tanadi | kryadi
  deriving DecidableEq, Repr

inductive Affix where
  | yak | shap | shyan | shnu | sha | shnam | u | shna
  deriving DecidableEq, Repr

/-- Retain the grammatical identity even when marker loss leaves the same
sounds, e.g. śap and śa both yield a, yak and śyan both yield ya. -/
def body : Affix → String
  | .yak | .shyan => "ya"
  | .shap | .sha => "a"
  | .shnu => "nu"
  | .shnam => "na"
  | .u => "u"
  | .shna => "nā"

structure Stage where
  left : List Char
  sign : Affix
  right : List Char
  deriving DecidableEq, Repr

/-- The uninflected pieces joined mechanically, prior to further grammar. -/
def Stage.join (st : Stage) : String :=
  String.mk (st.left ++ (body st.sign).toList ++ st.right)

def suffixed (r : String) (a : Affix) : Stage := ⟨r.toList, a, []⟩

/-- Scan the reversed spelling up to the first vowel, retaining both parts
in reverse order. The Sanskrit bases in the śnam branch have a vowel. -/
def backCut : List Char → List Char × List Char
  | [] => ([], [])
  | x :: xs =>
    if x ∈ vowelChars then (x :: xs, [])
    else let p := backCut xs
         (p.1, x :: p.2)

theorem backCut_at (cs rest : List Char) (v : Char)
    (hv : v ∈ vowelChars) (hn : ∀ c ∈ cs, c ∉ vowelChars) :
    backCut (cs ++ v :: rest) = (v :: rest, cs) := by
  induction cs with
  | nil => simp [backCut, hv]
  | cons c cs ih =>
    have hc := hn c (by simp)
    have ht : ∀ x ∈ cs, x ∉ vowelChars := fun x hx => hn x (by simp [hx])
    simp [backCut, hc, ih ht]

def insertShnam (r : String) : Stage :=
  let parts := backCut r.toList.reverse
  ⟨parts.1.reverse, .shnam, parts.2.reverse⟩

theorem shnam_at_last_vowel (xs ys : List Char) (v : Char)
    (hv : v ∈ vowelChars) (hn : ∀ c ∈ ys, c ∉ vowelChars) :
    insertShnam (String.mk (xs ++ [v] ++ ys)) =
      ⟨xs ++ [v], .shnam, ys⟩ := by
  have hrev : ∀ c ∈ ys.reverse, c ∉ vowelChars :=
    fun c hc => hn c (by simpa using hc)
  simp [insertShnam, List.reverse_append, backCut_at ys.reverse xs.reverse v hv hrev]

def regular (g : Gana) (r : String) : Stage :=
  match g with
  | .bhvadi => suffixed r .shap
  | .divadi => suffixed r .shyan
  | .svadi => suffixed r .shnu
  | .tudadi => suffixed r .sha
  | .rudhadi => insertShnam r
  | .tanadi => suffixed r .u
  | .kryadi => suffixed r .shna

/-!
Special cases in 3.1.70–76 and 3.1.80. The eight spellings include both
uses of bhram discussed in the Kāśikā. The forms dhinv and kṛṇv are
already augmented with num. Their final v is changed to a, before 6.4.48.
See the commentary on each rule, especially
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.70.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.71.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.72.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.74.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.75.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.76.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.80.htm
-/

def eight : List String :=
  ["bhrāś", "bhlāś", "bhram", "kram", "klam", "tras", "truṭ", "laṣ"]

def named : List String :=
  eight ++ ["yas", "śru", "akṣ", "takṣ", "kṛ", "dhinv", "kṛṇv"]

def variants (r : String) (a : Affix) : List Stage :=
  [suffixed r a, suffixed r .shap]

def agent (g : Gana) (r : String) (preverb : Option String) (s : Sense) : List Stage :=
  if r ∈ eight then variants r .shyan
  else if r = "yas" then
    if preverb = none ∨ preverb = some "sam" then variants r .shyan
    else [regular g r]
  else if r = "śru" then [suffixed "śṛ" .shnu]
  else if r = "akṣ" ∨ (r = "takṣ" ∧ s = .makingThin) then variants r .shnu
  else if r = "kṛ" then [suffixed r .u]
  else if r = "dhinv" ∨ r = "kṛṇv" then [⟨r.toList.dropLast ++ ['a'], .u, []⟩]
  else [regular g r]

def vikarana (g : Gana) (r : String) (p : Option String) (s : Sense) :
    Following → List Stage
  | .sarva .kartari => agent g r p s
  | .sarva .karma | .sarva .bhava => [suffixed r .yak]
  | _ => []

theorem regular_agent (g : Gana) (r : String) (p : Option String) (s : Sense)
    (h : r ∉ named) :
    vikarana g r p s (.sarva .kartari) = [regular g r] := by
  simp only [named, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  simp [vikarana, agent, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇]

theorem no_yak_in_agent (g : Gana) (r : String) (p : Option String) (s : Sense) :
    ∀ st ∈ agent g r p s, st.sign ≠ .yak := by
  have rg : (regular g r).sign ≠ .yak := by
    cases g <;> simp [regular, suffixed, insertShnam]
  unfold agent
  repeat' split
  all_goals simp [variants, suffixed, rg]

/-- Only the two optional śyan and śnu families branch. The test works
across the regular gaṇas and excludes spurious alternatives for the coupled
changes in śru, dhinv and kṛṇv. -/
theorem two_stems_iff (g : Gana) (r : String) (p : Option String) (s : Sense) :
    (vikarana g r p s (.sarva .kartari)).length = 2 ↔
      r ∈ eight ∨ (r = "yas" ∧ (p = none ∨ p = some "sam")) ∨
        r = "akṣ" ∨ (r = "takṣ" ∧ s = .makingThin) := by
  by_cases he : r ∈ eight
  · simp [vikarana, agent, he, variants]
  by_cases hy : r = "yas"
  · subst r
    by_cases hp : p = none ∨ p = some "sam" <;>
      simp [vikarana, agent, he, hp, variants]
  by_cases hs : r = "śru"
  · subst r
    simp [vikarana, agent, he]
  by_cases hn : r = "akṣ" ∨ (r = "takṣ" ∧ s = .makingThin)
  · simp [vikarana, agent, he, hy, hs, hn, variants]
  simp only [vikarana, agent, if_neg he, if_neg hy, if_neg hs, if_neg hn]
  repeat' split
  all_goals simp [he, hy, hn]

-- coverage: 3.1.67 | yak_iff | Exactly the model's bhāva and karma sārvadhātuka positions give yak, independent of lexical alternatives.
theorem yak_iff (g : Gana) (r : String) (p : Option String) (s : Sense) (e : Following) :
    suffixed r .yak ∈ vikarana g r p s e ↔ e = .sarva .bhava ∨ e = .sarva .karma := by
  have h : suffixed r .yak ∉ agent g r p s :=
    fun hx => no_yak_in_agent g r p s _ hx rfl
  cases e with
  | sarva u => cases u <;> simp [vikarana, h]
  | _ => simp [vikarana]

-- coverage: 3.1.68 | default_shap | The regular bhvādi agent stem gets śap, in contrast to yak in the ordinary passive.
theorem default_shap (r : String) (p : Option String) (s : Sense) (h : r ∉ named) :
    vikarana .bhvadi r p s (.sarva .kartari) = [suffixed r .shap] ∧
    vikarana .bhvadi r p s (.sarva .karma) = [suffixed r .yak] :=
  ⟨regular_agent .bhvadi r p s h, rfl⟩

-- coverage: 3.1.69 | divadi_shyan | Select śyan for regular divādi agent stems and retain its identity even when yak has the same body.
theorem divadi_shyan (r : String) (p : Option String) (s : Sense) (h : r ∉ named) :
    vikarana .divadi r p s (.sarva .kartari) = [suffixed r .shyan] ∧
    (suffixed r .shyan).join = (suffixed r .yak).join ∧
    suffixed r .shyan ≠ suffixed r .yak := by
  exact ⟨regular_agent .divadi r p s h, rfl, by simp [suffixed]⟩

-- coverage: 3.1.70 | eight_choices | Each listed spelling receives both śyan and śap in the agent position, overriding its regular class.
theorem eight_choices (g : Gana) (r : String) (p : Option String) (s : Sense)
    (h : r ∈ eight) :
    vikarana g r p s (.sarva .kartari) = [suffixed r .shyan, suffixed r .shap] := by
  simp [vikarana, agent, h, variants]

-- coverage: 3.1.71 | bare_yas | Removing pra from divādi yas adds the śap alternative to śyan.
theorem bare_yas (s : Sense) :
    vikarana .divadi "yas" none s (.sarva .kartari) =
      [suffixed "yas" .shyan, suffixed "yas" .shap] ∧
    vikarana .divadi "yas" (some "pra") s (.sarva .kartari) =
      [suffixed "yas" .shyan] := ⟨rfl, rfl⟩

-- coverage: 3.1.72 | prefixed_yas_iff | With one upasarga, divādi yas takes the additional śap alternative precisely under sam.
theorem prefixed_yas_iff (pv : String) (s : Sense) :
    suffixed "yas" .shap ∈ vikarana .divadi "yas" (some pv) s (.sarva .kartari) ↔
      pv = "sam" := by
  change suffixed "yas" .shap ∈
    (if (some pv : Option String) = none ∨ some pv = some "sam" then
        variants "yas" .shyan else [regular .divadi "yas"]) ↔ _
  by_cases h : pv = "sam" <;> simp [h, regular, variants, suffixed]

-- coverage: 3.1.73 | svadi_shnu | A regular svādi agent stem retains the whole root before śnu.
theorem svadi_shnu (r : String) (p : Option String) (s : Sense) (h : r ∉ named) :
    vikarana .svadi r p s (.sarva .kartari) = [suffixed r .shnu] :=
  regular_agent .svadi r p s h

-- coverage: 3.1.74 | shru_pair | Agent śru couples the śṛ substitution with śnu, while the passive retains śru at this step.
theorem shru_pair (p : Option String) (s : Sense) :
    vikarana .bhvadi "śru" p s (.sarva .kartari) = [suffixed "śṛ" .shnu] ∧
    vikarana .bhvadi "śru" p s (.sarva .karma) = [suffixed "śru" .yak] :=
  ⟨rfl, rfl⟩

-- coverage: 3.1.75 | aks_choices | Bhvādi akṣ in the sense of pervasion admits śnu and śap in agent usage.
theorem aks_choices (p : Option String) (s : Sense) :
    vikarana .bhvadi "akṣ" p s (.sarva .kartari) =
      [suffixed "akṣ" .shnu, suffixed "akṣ" .shap] := rfl

-- coverage: 3.1.76 | taks_choices | For bhvādi takṣ the additional śnu alternative is restricted to the sense of making thin.
theorem taks_choices (p : Option String) (s : Sense) :
    vikarana .bhvadi "takṣ" p s (.sarva .kartari) =
      (if s = .makingThin then [suffixed "takṣ" .shnu, suffixed "takṣ" .shap]
       else [suffixed "takṣ" .shap]) := by
  cases s <;> rfl

-- coverage: 3.1.77 | tudadi_sha | Regular tudādi takes śa, distinguished from śap despite their equal segmental realization.
theorem tudadi_sha (r : String) (p : Option String) (s : Sense) (h : r ∉ named) :
    vikarana .tudadi r p s (.sarva .kartari) = [suffixed r .sha] ∧
    (suffixed r .sha).join = (suffixed r .shap).join ∧
    suffixed r .sha ≠ suffixed r .shap := by
  exact ⟨regular_agent .tudadi r p s h, rfl, by simp [suffixed]⟩

-- coverage: 3.1.78 | rudhadi_infix | Derive śnam after the last vowel and before an arbitrary consonantal tail in a regular rudhādi agent stem.
theorem rudhadi_infix (xs ys : List Char) (v : Char) (p : Option String) (s : Sense)
    (hv : v ∈ vowelChars) (hn : ∀ c ∈ ys, c ∉ vowelChars)
    (h : String.mk (xs ++ [v] ++ ys) ∉ named) :
    vikarana .rudhadi (String.mk (xs ++ [v] ++ ys)) p s (.sarva .kartari) =
      [⟨xs ++ [v], .shnam, ys⟩] := by
  rw [regular_agent _ _ _ _ h]
  exact congrArg (fun st => [st]) (shnam_at_last_vowel xs ys v hv hn)

-- coverage: 3.1.79 | tanadi_u | Attach u to regular tanādi stems and explicitly to kṛñ without extending other tanādi operations.
theorem tanadi_u (r : String) (p : Option String) (s : Sense) (h : r ∉ named) :
    vikarana .tanadi r p s (.sarva .kartari) = [suffixed r .u] ∧
    vikarana .tanadi "kṛ" p s (.sarva .kartari) = [suffixed "kṛ" .u] :=
  ⟨regular_agent .tanadi r p s h, rfl⟩

-- coverage: 3.1.80 | v_to_a_and_u | In both post-num roots replace final v with a alongside u in the agent branch, before subsequent a-deletion.
theorem v_to_a_and_u (p : Option String) (s : Sense) :
    vikarana .bhvadi "dhinv" p s (.sarva .kartari) = [suffixed "dhina" .u] ∧
    vikarana .bhvadi "kṛṇv" p s (.sarva .kartari) = [suffixed "kṛṇa" .u] ∧
    vikarana .bhvadi "dhinv" p s (.sarva .karma) = [suffixed "dhinv" .yak] :=
  ⟨rfl, rfl, rfl⟩

-- coverage: 3.1.81 | kryadi_shna | Regular kryādi agent stems take śnā before any later substitution or optional provisions.
theorem kryadi_shna (r : String) (p : Option String) (s : Sense) (h : r ∉ named) :
    vikarana .kryadi r p s (.sarva .kartari) = [suffixed r .shna] :=
  regular_agent .kryadi r p s h

/-! These checks use actual irregular and regular spellings. Joined results
are intermediate strings before retroflexion, vowel grade, etc. -/

example : (vikarana .rudhadi "rudh" none .ordinary (.sarva .kartari)).map Stage.join =
    ["runadh"] ∧
    (vikarana .rudhadi "bhid" none .ordinary (.sarva .kartari)).map Stage.join =
    ["bhinad"] := by decide

example : (vikarana .bhvadi "akṣ" none .ordinary (.sarva .kartari)).map Stage.join =
    ["akṣnu", "akṣa"] ∧
    (vikarana .bhvadi "takṣ" none .ordinary (.sarva .kartari)).map Stage.join =
    ["takṣa"] ∧
    (vikarana .kryadi "krī" none .ordinary (.sarva .kartari)).map Stage.join =
    ["krīnā"] := by decide

theorem no_vikarana_in_lung (g : Gana) (r : String) (p : Option String) (s : Sense)
    (u : PastUse) : vikarana g r p s (.lungTa u) = [] := rfl

end Panini.Batch.B035
