import Panini.Derivation.GradeDomain
import Panini.Batch.B005
import Panini.Batch.B152
import Panini.Batch.B167
import Panini.Batch.B192
import Panini.Batch.B200

/-!
# What becomes visible when ktvā or niṣṭhā loses k-it status?

We retain B005's analysed monosyllabic roots, their lexical identities
and the supplied use and śap class. The visible suffixes are ktvā, kta
and the uninflected ktavatu stem. No reduplication of san is attempted.
iṭ presence is supplied except in the explicit B167 comparisons below.
The guṇa operation assumes the simple stem of 7.3.84, 86 and no other
grade prescription. Outputs stop before independent lexical changes,
prefixed sandhi or inflection.

The Kāśikā explicitly gives the fixed lists priority over the phonological
option in 1.2.26. On ktvā before th/ph we adopt the Nyāsa's reading of
the counterexamples to 1.2.23, excluding the competing option when the
required n is absent. For ṛt we take the branch without īyaṅ. For 1.2.21
we use the śap restriction and for 1.2.25 the Kāśyapa option. As in B005,
the spelling pū designates pūṅ and vid the root meaning 'know'.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.8.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/02/
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.23.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.24.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.25.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.26.htm
-/

namespace Panini.Derivation.KitBlocks

open Batch Grammar Integration
open B005 (Root Context Status)
open B163 (Phone Stem)
open B167 (KForm)

def nucleus : B005.Vowel → B127.V
  | .a => .a | .«ā» => .aa | .i => .i | .«ī» => .ii
  | .u => .u | .«ū» => .uu | .«ṛ» => .r

def site (r : Root) : GradeDomain.Site :=
  ⟨r.onset.map Phone.listed, nucleus r.vowel, r.coda⟩

def wellFormed (r : Root) : Bool :=
  r.onset.all Initial.consonant && r.coda.all Initial.consonant

/-- Short i and u must be checked before B006 loses vowel quantity. -/
def offer (r : Root) (it : Bool) : List Bool := GradeDomain.choices (site r) it

theorem offer_shape (first : Sound) (rest : List Sound) (v : B005.Vowel)
    (last : Sound) (it : Bool) :
    offer ⟨first :: rest, v, [last]⟩ it =
      if first ∈ decode .h 14 ∧ last ∈ decode .r 14 ∧
        (v = .i ∨ v = .u) ∧ it = true then [true, false] else [] := by
  have h := GradeDomain.choices_eq (.listed first) (rest.map Phone.listed)
    (nucleus v) last it
  cases v <;> simpa [nucleus, offer, site, Phone.base] using h

-- connects: Panini.Batch.B006 | Panini.Derivation.GradeDomain | san_offer | San and ktvā have the same guarded 1.2.26 offer before lexical exceptions.
theorem san_offer (r : Root) (it : Bool) :
    offer r it =
      if GradeDomain.shortIk (site r).vowel && (site r).coda.length == 1 then
        B006.kitChoices ((site r).stem.map Phone.base) .san it else [] := by
  unfold offer GradeDomain.choices
  split
  · unfold B006.kitChoices
    split <;> simp
  · rfl

/-- Add a phonological option only to an otherwise unmarked result. -/
def overlay (old : Status) (new : List Bool) : Status :=
  if old = .akit ∧ new = [true, false] then .either else old

def specialEnd (r : Root) : Bool :=
  decide (r.coda.getLast? ∈ [some Sound.th, some Sound.ph])

def ktva (r : Root) (it : Bool) : Status :=
  let old := B005.ktva r it
  if specialEnd r then old else overlay old (offer r it)

def san (r : Root) (it : Bool) : Status :=
  overlay (B005.san r (if it then .i else .s)) (offer r it)

def status (r : Root) (ctx : Context) : KForm → Status
  | .ktva => ktva r ctx.hasIt
  | .kta | .ktavat => B005.nistha r ctx

-- coverage: 1.2.18 | new_option_iff | Characterize exactly which earlier default losses are reopened by the 1.2.26 offer, requiring actual iṭ.
-- coverage: 1.2.26 | new_option_iff | Extend the earlier ktvā model by the short-vowel option, respecting the fixed lists and the th or ph restriction.
-- connects: Panini.Batch.B005 | Panini.Derivation.GradeDomain | new_option_iff | Exact difference between the earlier ktvā decision and the combined computation.
theorem new_option_iff (r : Root) (it : Bool) :
    ktva r it ≠ B005.ktva r it ↔
      it = true ∧ r ∉ B005.mrdGroup ++ B005.rudGroup ∧
      B005.nasalTail r.coda = false ∧ r ∉ B005.vancGroup ++ B005.kasyapaGroup ∧
      specialEnd r = false ∧ offer r it = [true, false] := by
  have core : ktva r it ≠ B005.ktva r it ↔
      B005.ktva r it = .akit ∧ specialEnd r = false ∧ offer r it = [true, false] := by
    unfold ktva overlay
    cases B005.ktva r it <;> cases specialEnd r <;>
      by_cases h : offer r it = [true, false] <;> simp [h]
  rw [core, B005.ktvaLoss]
  simp [and_assoc]

-- coverage: 1.2.7 | fixed_ktva | Both lexical lists protect mandatory k-it against the new phonological option.
theorem fixed_ktva (r : Root) (h : r ∈ B005.mrdGroup ∨ r ∈ B005.rudGroup) :
    ktva r true = .kit := by
  have hk := (B005.fixedKtva r).mpr h
  cases he : B005.ktva r true <;> simp [ktva, he, overlay, Status.paths] at hk ⊢

-- coverage: 1.2.8 | fixed_both | In the rud list both iṭ-initial san and ktvā remain obligatorily k-it even when B006 offers an unmarked branch.
theorem fixed_both (r : Root) (h : r ∈ B005.rudGroup) :
    ktva r true = .kit ∧ san r true = .kit := by
  exact ⟨fixed_ktva _ (.inr h), by simp [san, ((B005.sharedLicence r).mpr h).2, overlay]⟩

/-- This is the exact intersection inside the two fixed lists. -/
theorem overlaps :
    (B005.mrdGroup ++ B005.rudGroup).filter (fun r => decide (offer r true = [true, false])) =
      [⟨[.g], .u, [.dh]⟩, ⟨[.k], .u, [.«ṣ»]⟩, ⟨[.k, .l], .i, [.«ś»]⟩,
       ⟨[.r], .u, [.d]⟩, ⟨[.v], .i, [.d]⟩, ⟨[.m], .u, [.«ṣ»]⟩] := by decide

/-! ## The same marking controls the guṇa site and the nasal operation -/

def tail : KForm → Stem
  | .ktva => [.listed .t, .listed .v, .aa]
  | .kta => [.listed .t, .listed .a]
  | .ktavat => [.listed .t, .listed .a, .listed .v, .listed .a, .listed .t]

def analysis (k : KForm) (it marked : Bool) : GradeDomain.Analysis :=
  { suffix := {
      kind := .ardha
      first := if it then 'i' else 't'
      rest := if it then GradeDomain.code (tail k) else (GradeDomain.code (tail k)).tail
      mark := if marked then .kit else .free } }

def graded (r : Root) (k : KForm) (it marked : Bool) : Stem :=
  GradeDomain.realize (analysis k it marked) (site r)

def grades (r : Root) (ctx : Context) (k : KForm) : List Stem :=
  (status r ctx k).paths.map (graded r k ctx.hasIt)

theorem marked_preserves (r : Root) (k : KForm) (it : Bool) :
    graded r k it true = (site r).stem := by
  have hc : (analysis k it true).clear = false := rfl
  simp [graded, GradeDomain.realize, GradeDomain.guna?, GradeDomain.implicit_eq, hc]

-- connects: Panini.Batch.B005 | Panini.Derivation.GradeDomain | grade_visible | A change is possible precisely on an unmarked path at a qualifying final or light penultimate ik.
theorem grade_visible (r : Root) (k : KForm) (it marked : Bool) :
    graded r k it marked ≠ (site r).stem ↔
      marked = false ∧ (site r).position = true ∧
        Initial.ik (GradeAgreement.toInitial (nucleus r.vowel)) = true := by
  rw [graded, GradeDomain.realizes_iff]
  have hc : (analysis k it marked).clear = !marked := by cases marked <;> rfl
  simp [hc, site, and_left_comm]

theorem two_grades (r : Root) (ctx : Context) (k : KForm) :
    (∃ x y, grades r ctx k = [x, y] ∧ x ≠ y) ↔
      status r ctx k = .either ∧ (site r).position = true ∧
        Initial.ik (GradeAgreement.toInitial (nucleus r.vowel)) = true := by
  unfold grades
  cases status r ctx k <;> simp [Status.paths, marked_preserves]
  simp only [and_assoc, exists_eq_left']
  have iff := grade_visible r k ctx.hasIt false
  constructor
  · rintro ⟨_, _, rfl, rfl, h⟩
    exact (iff.mp (Ne.symm h)).2
  · intro h
    exact ⟨_, _, rfl, rfl, Ne.symm (iff.mpr ⟨rfl, h⟩)⟩

def nistha (k : KForm) : Prop := k = .kta ∨ k = .ktavat

-- coverage: 1.2.21 | nistha_two | Exactly the short-u penultimate, iṭ, śap and two licensed uses yield distinct guṇa outcomes for both niṣṭhā suffixes on a consonantal coda.
theorem nistha_two (r : Root) (ctx : Context) (k : KForm)
    (hk : nistha k) (valid : wellFormed r = true) :
    (∃ x y, grades r ctx k = [x, y] ∧ x ≠ y) ↔
      ctx.hasIt = true ∧ r.vowel = .u ∧ (∃ last, r.coda = [last]) ∧
        ctx.shap = true ∧ (ctx.use = .bhava ∨ ctx.use = .adikarman) := by
  have hs : status r ctx k = B005.nistha r ctx := by rcases hk with rfl | rfl <;> rfl
  rw [two_grades, hs, B005.optionalNistha]
  refine and_iff_left_of_imp ?_
  rintro ⟨_, hv, ⟨last, he⟩, _⟩
  have hal := (Bool.and_eq_true_iff.mp valid).2
  rw [he] at hal
  simp at hal
  rw [GradeDomain.position_iff]
  simp only [site, hv, he]
  exact ⟨.inr ⟨last, rfl, hal, rfl⟩, rfl⟩

-- coverage: 1.2.19 | nistha_forced | The five named roots plus pūṅ and the specified use of mṛṣ exhaust compulsory change on a seṭ niṣṭhā grade request.
-- coverage: 1.2.20 | nistha_forced | mṛṣ joins the forced-change set only in forbearance.
theorem nistha_forced (r : Root) (ctx : Context) (k : KForm) (hk : nistha k) :
    (site r).stem ∉ grades r ctx k ↔
      ctx.hasIt = true ∧
      (r ∈ B005.shiGroup ∨ r = B005.pung ∨ r = B005.mrsh ∧ ctx.forbear = true) := by
  have hs : status r ctx k = B005.nistha r ctx := by rcases hk with rfl | rfl <;> rfl
  rw [← B005.nisthaLoss, grades, hs]
  cases hb : B005.nistha r ctx <;> simp [Status.paths, marked_preserves]
  change (site r).stem ≠ graded r k ctx.hasIt false
  rw [ne_comm, grade_visible]
  have five : ∀ x ∈ B005.shiGroup, (site x).position = true ∧
      Initial.ik (GradeAgreement.toInitial (nucleus x.vowel)) = true := by decide
  rcases ((B005.nisthaLoss _ _).mp hb).2 with h | rfl | ⟨rfl, _⟩
  · exact ⟨rfl, five _ h⟩
  · decide
  · decide

/-! ## Independent iṭ choices

Pass the suffix beginning chosen in 7.2.50–51 into the marker decision.
This comparison is confined to kliś and pūṅ with the stated marks.
For pūñ the B167 decision is absent, which must remain distinct from
a licensed aniṭ choice.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
-/

def shape (r : Root) : B167.Shape :=
  ⟨r.onset, match r.vowel with
    | .a => .a | .«ā» => .aa | .i => .i | .«ī» => .ii
    | .u => .u | .«ū» => .uu | .«ṛ» => .shortR, r.coda⟩

def licensed (r : Root) (m : B167.ItMark) (k : KForm) : List (Bool × Status) :=
  let d := B167.choose {form := shape r, mark := m} (.participleOrGerund k)
  (B167.attach d [.t]).map fun xs =>
    let aug := decide (xs.head? = some .i)
    (aug, status r {hasIt := aug} k)

def klis : Root := ⟨[.k, .l], .i, [.«ś»]⟩

-- coverage: 1.2.22 | augmented_contrast | iṭ forces loss after pūṅ at all three suffixes, while its absence preserves k-it.
-- coverage: 7.2.50 | augmented_contrast | Both iṭ options from kliś retain k-it here despite the phonological offer for seṭ ktvā.
-- coverage: 7.2.51 | augmented_contrast | Feed both licences after pūṅ into 1.2.22 and reject the pūñ reading in this comparison.
-- connects: Panini.Batch.B005 | Panini.Batch.B167 | augmented_contrast | Independent augment paths agree on iṭ and diverge on the marking of the seṭ branch.
theorem augmented_contrast (k : KForm) :
    licensed B005.pung .ng k = [(false, .kit), (true, .akit)] ∧
    licensed B005.pung .ny k = [] ∧
    licensed klis .other k = [(false, .kit), (true, .kit)] ∧
    licensed klis .longU k = [(false, .kit), (true, .kit)] := by
  cases k <;> decide

/-! ## Visible consequences for seṭ forms

At the three specified nasal endings we assume an anidit root and the
regular 6.4.24 context. B005 writes the two -ñc examples homorganically.
We supply the underlying dental n at this locus to B152, whose spelling
convention is anc. The checked effective marker must replace B152's
ordinary default for iṭ-augmented ktvā. Retained n passes through
anusvāra and then internal parasavarṇa. Before iṭ the guṇa vowels of
śī and pū pass through the ec substitution.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.58.htm
-/

inductive Stop where
  | dental | labial | palatal
  deriving DecidableEq, Repr

def Stop.sound : Stop → Sound
  | .dental => .th | .labial => .ph | .palatal => .c

def Stop.next : Stop → B192.Phone
  | .dental => .stop .dental .tenuisAsp
  | .labial => .stop .labial .tenuisAsp
  | .palatal => .stop .palatal .tenuis

def Stop.nasal : Stop → Sound
  | .dental => .n | .labial => .m | .palatal => .«ñ»

/-- Only the next stop and the internal position affect these two steps. -/
def retained (z : Stop) : List Stem :=
  (B192.nasals .internal [] .dental z.next []).flatMap fun q =>
    if q = .anusvara then
      (B200.parasavarna .anusvara z.sound false).filterMap fun s =>
        match s with
        | .bare x => some [.listed x, .listed z.sound]
        | _ => none
    else []

-- coverage: 8.3.24 | internal_n | Internal retained n gives anusvāra before the three tested jhal stops.
-- coverage: 8.4.58 | internal_n | Internal anusvāra before th, ph or c yields precisely n, m or ñ respectively.
-- connects: Panini.Batch.B192 | Panini.Batch.B200 | internal_n | The first nasal replacement feeds the second, preserving the stop that governed both.
theorem internal_n (z : Stop) :
    retained z = [[.listed z.nasal, .listed z.sound]] := by cases z <;> decide

def nasalCoda (z : Stop) (marked : Bool) : List Stem :=
  let last := Strong.slp (.listed z.sound)
  let s := B152.Suffix.other 'i' (if marked then .kit else .neither)
  (B152.stems (String.mk ['n', last]) s).flatMap fun w =>
    if w = String.mk [last] then [[.listed z.sound]]
    else if w = String.mk ['n', last] then retained z
    else []

-- coverage: 6.4.24 | nasal_coda | The effective k marking alone deletes penultimate n on the three anidit tails. Otherwise retain the homorganic nasal.
-- connects: Panini.Batch.B152 | Panini.Batch.B200 | nasal_coda | Only the surviving n of the edited coda can undergo internal parasavarṇa.
theorem nasal_coda (z : Stop) (marked : Bool) :
    nasalCoda z marked = if marked then [[.listed z.sound]]
      else [[.listed z.nasal, .listed z.sound]] := by
  cases z <;> cases marked <;> decide

/-- Return the stem immediately before the i of the suffix. The input is
the output of the actual guṇa step. The only vowel junction implemented
here is e/o before i. -/
def beforeIt (xs : Stem) (marked : Bool) : List Stem :=
  match xs.reverse with
  | .listed .th :: .listed .n :: rev => (nasalCoda .dental marked).map (rev.reverse ++ ·)
  | .listed .ph :: .listed .n :: rev => (nasalCoda .labial marked).map (rev.reverse ++ ·)
  | .listed .c :: .listed .«ñ» :: rev => (nasalCoda .palatal marked).map (rev.reverse ++ ·)
  | .listed .e :: rev =>
      [rev.reverse ++ (B126.beforeVowel (.p .e)).map Phonemes.from126]
  | .listed .o :: rev =>
      [rev.reverse ++ (B126.beforeVowel (.p .o)).map Phonemes.from126]
  | _ => [xs]

def branch (r : Root) (k : KForm) (marked : Bool) : List Stem :=
  (beforeIt (graded r k true marked) marked).map (· ++ (.listed .i :: tail k))

/-- Only augmented branches are passed to the local spelling operations.
No result is a rejection of this route, including unsupported open roots.
Closed roots outside the three nasal shapes receive just the grade and
suffix operation. No claim of a complete phonology is made for them. -/
def outputs (r : Root) (ctx : Context) (k : KForm) : List Stem :=
  if ctx.hasIt && wellFormed r &&
      decide (r.coda ≠ [] ∨ r = B005.pung ∨ r = ⟨[.«ś»], .«ī», []⟩) then
    (status r ctx k).paths.flatMap (branch r k)
  else []

def words (r : Root) (ctx : Context) (k : KForm) : List String :=
  (outputs r ctx k).map Nasal.spell

def augmented : Context := {hasIt := true}

-- coverage: 6.1.78 | open_roots | The actual guṇa of pūṅ and śīṅ feeds the av and ay substitutions before iṭ on the niṣṭhā paths.
-- connects: Panini.Derivation.GradeDomain | Panini.Batch.B126 | open_roots | Pass the grade-selected final vowel into the independent ec expansion, retaining iṭ and the suffix.
theorem open_roots :
    words B005.pung augmented .ktva = ["pavitvā"] ∧
    words B005.pung augmented .kta = ["pavita"] ∧
    words B005.pung augmented .ktavat = ["pavitavat"] ∧
    words ⟨[.«ś»], .«ī», []⟩ augmented .kta = ["śayita"] ∧
    words ⟨[.«ś»], .«ī», []⟩ augmented .ktavat = ["śayitavat"] := by decide

/-- Actual underlying nasal plus th or ph. The two paths have identical
guṇa results because the vowel is followed by a cluster. -/
def nasalRoot (o : List Sound) (v : B005.Vowel) (z : Stop) : Root :=
  ⟨o, v, [.n, z.sound]⟩

theorem after_cluster (o : List Sound) (v : B005.Vowel) (z : Stop)
    (marked : Bool) :
    graded (nasalRoot o v z) .ktva true marked = (site (nasalRoot o v z)).stem := by
  apply (GradeDomain.cluster_excludes _ _ _).2
  change Initial.cluster [.n, z.sound] = true
  cases z <;> decide

theorem nasal_option (o : List Sound) (v : B005.Vowel) (z : Stop)
    (hz : z = .dental ∨ z = .labial) (it : Bool) :
    ktva (nasalRoot o v z) it = if it then .either else .kit := by
  have stop : z.sound = .th ∨ z.sound = .ph := by
    rcases hz with rfl | rfl <;> decide
  have special : specialEnd (nasalRoot o v z) = true := by
    rcases hz with rfl | rfl <;> rfl
  rw [ktva, special]
  exact B005.nasalKtva _ it [] z.sound rfl stop

-- coverage: 1.2.23 | nasal_pair | On every analysed n plus th or ph tail the seṭ ktvā paths coincide at grade but diverge by exactly the homorganic nasal.
-- connects: Panini.Batch.B005 | Panini.Batch.B152 | nasal_pair | Apply both effective marker paths to the same consonant cluster, distinguishing nasal loss from vowel grading.
theorem nasal_pair (o : List Sound) (v : B005.Vowel) (z : Stop)
    (hz : z = .dental ∨ z = .labial) (onset : o.all Initial.consonant = true) :
    let r := nasalRoot o v z
    let front := o.map Phone.listed ++ [Phonemes.ofVowel (nucleus v)]
    grades r augmented .ktva = [(site r).stem, (site r).stem] ∧
    outputs r augmented .ktva =
      [front ++ [.listed z.sound] ++ GradeDomain.itva,
       front ++ [.listed z.nasal, .listed z.sound] ++ GradeDomain.itva] := by
  dsimp only
  have hs : status (nasalRoot o v z) augmented .ktva = .either :=
    nasal_option o v z hz true
  have wf : wellFormed (nasalRoot o v z) = true := by
    rw [wellFormed]
    exact Bool.and_eq_true_iff.mpr ⟨onset, by cases z <;> rfl⟩
  constructor
  · simp only [grades, hs, Status.paths, List.map_cons, List.map_nil,
      show augmented.hasIt = true from rfl, after_cluster]
  · have pos : (nasalRoot o v z).coda ≠ [] := by simp [nasalRoot]
    simp only [outputs, show augmented.hasIt = true from rfl, wf, pos, true_or,
      decide_true, Bool.and_true, if_true, hs, Status.paths, List.flatMap_cons,
      List.flatMap_nil, branch, after_cluster]
    rcases hz with rfl | rfl <;>
      simp [GradeDomain.Site.stem, GradeDomain.Site.fill, site, nasalRoot,
        Stop.sound, beforeIt, nasal_coda, Stop.nasal] <;> rfl

theorem nasal_examples :
    words ⟨[.g, .r], .a, [.n, .th]⟩ augmented .ktva = ["grathitvā", "granthitvā"] ∧
    words ⟨[.g], .u, [.n, .ph]⟩ augmented .ktva = ["guphitvā", "gumphitvā"] ∧
    offer ⟨[.g], .u, [.ph]⟩ true = [true, false] ∧
    words ⟨[.g], .u, [.ph]⟩ augmented .ktva = ["gophitvā"] ∧
    B152.stems "granT" .iKtva = ["granT"] := by decide

-- coverage: 1.2.24 | vanc_forms | Two effective markings give loss versus retention for vañc and luñc, but vary the vowel grade for ṛt.
-- connects: Panini.Batch.B005 | Panini.Batch.B200 | vanc_forms | The unmarked nasal branch keeps a homorganic ñ before c. Bare ṛt uses guṇa without nasal deletion.
theorem vanc_forms :
    B005.vancGroup.map (fun r => words r augmented .ktva) =
      [["vacitvā", "vañcitvā"], ["lucitvā", "luñcitvā"], ["ṛtitvā", "artitvā"]] ∧
    words ⟨[.v], .«ṛ», [.t]⟩ augmented .ktva = ["vartitvā"] ∧
    words ⟨[.v], .a, [.«ñ», .c]⟩ {hasIt := false} .ktva = [] := by decide

-- coverage: 1.2.25 | kasyapa | On all three roots the actual grade step agrees with both B005 branches, and the two distinct results survive joining itvā.
-- connects: Panini.Batch.B005 | Panini.Derivation.GradeDomain | kasyapa | Recover the supplied-grade calculation using the independently tested penultimate position and effective marker.
theorem kasyapa (r : Root) (h : r ∈ B005.kasyapaGroup) :
    (grades r augmented .ktva).map (List.map Phone.base) =
      B005.gradeStems r (B005.ktva r true) ∧
    outputs r augmented .ktva =
      [r.onset.map Phone.listed ++ [.listed .«ṛ»] ++ r.coda.map Phone.listed ++ GradeDomain.itva,
       r.onset.map Phone.listed ++ [.listed .a, .listed .r] ++
        r.coda.map Phone.listed ++ GradeDomain.itva] ∧
    (outputs r augmented .ktva).Nodup := by
  simp only [B005.kasyapaGroup, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

theorem mrsh_comparison :
    words B005.mrsh augmented .ktva = ["mṛṣitvā", "marṣitvā"] ∧
    words B005.mrsh {augmented with forbear := true} .kta = ["marṣita"] ∧
    words B005.mrsh augmented .kta = ["mṛṣita"] ∧
    words B005.mrsh {augmented with forbear := true} .ktavat = ["marṣitavat"] ∧
    words B005.mrsh augmented .ktavat = ["mṛṣitavat"] := by decide

/-! ## Filtering the shared 1.2.26 offer -/

theorem ktva_protected (r : Root) (ho : offer r true = [true, false])
    (endOK : specialEnd r = false) :
    ktva r true =
      if r ∈ B005.mrdGroup ∨ r ∈ B005.rudGroup then .kit else .either := by
  by_cases h : r ∈ B005.mrdGroup ∨ r ∈ B005.rudGroup
  · rw [if_pos h, fixed_ktva _ h]
  · have no := mt (B005.fixedKtva r).mp h
    rw [if_neg h, ktva, endOK]
    cases he : B005.ktva r true <;> simp [he, Status.paths, overlay, ho] at no ⊢

-- coverage: 1.2.26 | san_protected | The identical short-i/u offer for augmented san yields two markers outside the rud list even where ktvā is fixed by 1.2.7.
theorem san_protected (r : Root) (ho : offer r true = [true, false]) :
    san r true = if r ∈ B005.rudGroup then .kit else .either := by
  have outside : Sound.i ∉ decode .jh 14 := by decide
  by_cases h : r ∈ B005.rudGroup <;> simp [san, B005.san, h, outside, overlay, ho]

-- coverage: 1.2.26 | ktva_two | On ordinary consonant-initial offered sites, two distinct grades survive exactly outside the fixed lists.
theorem ktva_two (first last : Sound) (rest : List Sound) (v : B005.Vowel)
    (hi : first ∈ decode .h 14) (hl : last ∈ decode .r 14)
    (hv : v = .i ∨ v = .u)
    (ends : specialEnd ⟨first :: rest, v, [last]⟩ = false) :
    let r : Root := ⟨first :: rest, v, [last]⟩
    (∃ x y, grades r augmented .ktva = [x, y] ∧ x ≠ y) ↔
      r ∉ B005.mrdGroup ++ B005.rudGroup := by
  have ho : offer ⟨first :: rest, v, [last]⟩ true = [true, false] := by
    rw [offer_shape, if_pos ⟨hi, hl, hv, rfl⟩]
  have hal : Initial.consonant last = true := by
    revert hl
    cases last <;> decide
  dsimp only
  rw [two_grades, status, show augmented.hasIt = true from rfl,
    ktva_protected _ ho ends, GradeDomain.position_iff]
  split
  · rename_i mem
    simp [List.mem_append.mpr mem]
  · rename_i miss
    have no := mt List.mem_append.mp miss
    simp only [no, not_false_eq_true, iff_true, true_and]
    rcases hv with rfl | rfl <;> exact ⟨.inr ⟨last, rfl, hal, rfl⟩, rfl⟩

theorem no_it (r : Root) (ctx : Context) (k : KForm) (h : ctx.hasIt = false) :
    status r ctx k = .kit ∧ grades r ctx k = [(site r).stem] ∧ outputs r ctx k = [] := by
  have hk : status r ctx k = .kit := by
    cases k <;> simp [status, B005.nistha, ktva, B005.ktva, overlay, h]
  exact ⟨hk, by simp [grades, hk, Status.paths, marked_preserves], by simp [outputs, h]⟩

theorem malformed_rejected (r : Root) (ctx : Context) (k : KForm)
    (h : wellFormed r = false) : outputs r ctx k = [] := by
  simp [outputs, h]

theorem nistha_examples :
    B005.shiGroup.map (fun r => words r augmented .kta) =
      [["śayita"], ["svedita"], ["medita"], ["kṣvedita"], ["dharṣita"]] ∧
    B005.shiGroup.map (fun r => words r augmented .ktavat) =
      [["śayitavat"], ["sveditavat"], ["meditavat"], ["kṣveditavat"], ["dharṣitavat"]] ∧
    words ⟨[.s, .v], .i, [.d]⟩ {hasIt := false} .kta = [] := by decide

def dyut : Root := ⟨[.d, .y], .u, [.t]⟩

theorem same_root_controls :
    words dyut augmented .ktva = ["dyutitvā", "dyotitvā"] ∧
    san dyut true = .either ∧
    words dyut {augmented with use := .bhava, shap := true} .kta =
      ["dyutita", "dyotita"] ∧
    words dyut {augmented with use := .adikarman, shap := true} .kta =
      ["dyutita", "dyotita"] ∧
    words dyut {augmented with use := .bhava} .kta = ["dyutita"] ∧
    words dyut {augmented with shap := true} .kta = ["dyutita"] ∧
    ktva ⟨[.d, .y], .«ū», [.t]⟩ true = .akit := by decide

/-- The unrestricted offer is useful evidence but is insufficient for
a final marker decision. For kliś it would overgenerate a second form.
For likh it corrects the earlier incomplete default. -/
-- connects: Panini.Batch.B005 | Panini.Derivation.GradeDomain | model_boundaries | Show both directions of disagreement when either restricted function is applied without the other.
theorem model_boundaries :
    let likh : Root := ⟨[.l], .i, [.kh]⟩
    B005.ktva likh true = .akit ∧
    words likh augmented .ktva = ["likhitvā", "lekhitvā"] ∧
    (GradeDomain.forms (site klis) true).map Nasal.spell =
      ["kliśitvā", "kleśitvā"] ∧
    words klis augmented .ktva = ["kliśitvā"] ∧
    san klis true = .either ∧
    san ⟨[.v], .i, [.d]⟩ true = .kit ∧
    outputs ⟨[.v], .i, [.a]⟩ augmented .ktva = [] := by decide

end Panini.Derivation.KitBlocks
