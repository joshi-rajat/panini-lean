import Std

/-!
# Selected junctions at Aṣṭādhyāyī 6.1.121–140

This file treats local operations in continuous speech with the word
boundaries and morphological analyses supplied. A form is an IAST character
sequence, with no spaces or avagraha. The digit 3 marks pluta. Alternatives
are lists of outputs for a single junction. These are independent experiments
on restricted domains, with no global ordering claim.

Text and numbering follow the pinned data, including *samparyupebhyaḥ* in 137.
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
-/

namespace Panini.Batch.B129

abbrev Form := List Char

inductive Register where
  | speech | yajus | otherVedic
  deriving DecidableEq, Repr

/-- Sublanguage with a, i, u, ṛ as the short vowels. Long and pluta
counterparts occur only on the left in the vowel junctions below. -/
inductive Quality where
  | a | i | u | vocalicR
  deriving DecidableEq, Repr

def Quality.short : Quality → Char
  | .a => 'a'
  | .i => 'i'
  | .u => 'u'
  | .vocalicR => 'ṛ'

def Quality.long : Quality → Char
  | .a => 'ā'
  | .i => 'ī'
  | .u => 'ū'
  | .vocalicR => 'ṝ'

/-- Restricted coalescence for a or ā before a short vowel. -/
def joinA : Quality → Form
  | .a => ['ā']
  | .i => ['e']
  | .u => ['o']
  | .vocalicR => ['a','r']

/-!
## 121–124

Kāśikā on 121–122 gives accented and unaccented contrasts, and go + agram.
https://avg-sanskrit.org/sutras/6-1-121.html
https://avg-sanskrit.org/sutras/6-1-122.html
On avaṅ as replacement of the final o and the compulsory Indra case,
see the University of Calicut teaching example and Kāśikā on 124.
https://sde.uoc.ac.in/sites/default/files/sde_videos/sanskrit.pdf#page=38
https://ashtadhyayi.com/sutraani/ssk45
-/

inductive Eng where
  | e | o
  deriving DecidableEq

def Eng.sound : Eng → Char
  | .e => 'e'
  | .o => 'o'

def avapathasTail : Form := ['v','a','p','a','t','h','ā','s']

/-- Ordinary eṅ + short a in competition with just 121. The tail starts
*after* a. Assume the left word is not go and no other retention rule
is in force. The accent flag refers to the following word. -/
def engA (reg : Register) (low : Bool) (v : Eng) (tail : Form) : Form :=
  if reg = .yajus ∧ low = true ∧ tail = avapathasTail then
    v.sound :: 'a' :: tail
  else v.sound :: tail

-- coverage: 6.1.121 | avapathas_retained_iff | Among ordinary eṅ plus short a junctions, test Yajus, accent and the full following avapathās.
theorem avapathas_retained_iff (reg : Register) (low : Bool) (v : Eng) (tail : Form) :
    engA reg low v tail = v.sound :: 'a' :: tail ↔
      reg = .yajus ∧ low = true ∧ tail = avapathasTail := by
  unfold engA
  split
  · exact iff_of_true rfl ‹_›
  · rename_i h
    refine iff_of_false ?_ h
    intro e
    have bad := congrArg List.length e
    simp at bad

def indraTail : Form := ['n','d','r','a']

/-- The final o of pada go becomes ava, after which a coalesces. -/
def withAvang (q : Quality) (tail : Form) : Form :=
  ['g','a','v'] ++ joinA q ++ tail

/-- The ordinary outputs retained here are pūrvarūpa before a and
av before other vowels. No later optional v-deletion is modeled. -/
def regularGo (q : Quality) (tail : Form) : Form :=
  if q = .a then ['g','o'] ++ tail else ['g','a','v',q.short] ++ tail

/-- A lexical go in both speech and verse. The special Indra case
uses the bare stem as the entire following word. -/
def goForms (_reg : Register) (q : Quality) (tail : Form) : List Form :=
  if q = .i ∧ tail = indraTail then [withAvang q tail]
  else if q = .a then
    [['g','o','a'] ++ tail, regularGo q tail, withAvang q tail]
  else [regularGo q tail, withAvang q tail]

-- coverage: 6.1.122 | go_before_a | Across registers go before short a admits hiatus beside pūrvarūpa and the separate avaṅ outcome.
theorem go_before_a (reg : Register) (tail : Form) :
    goForms reg .a tail =
      [['g','o','a'] ++ tail, ['g','o'] ++ tail, ['g','a','v','ā'] ++ tail] := by
  rfl

-- coverage: 6.1.123 | avang_alternative | In the four short-vowel contexts outside bare Indra, avaṅ coalescence and a distinct ordinary output are possible.
theorem avang_alternative (reg : Register) (q : Quality) (tail : Form)
    (h : ¬ (q = .i ∧ tail = indraTail)) :
    withAvang q tail ∈ goForms reg q tail ∧
    regularGo q tail ∈ goForms reg q tail ∧
    withAvang q tail ≠ regularGo q tail := by
  unfold goForms
  rw [if_neg h]
  cases q <;> simp [withAvang, regularGo, joinA, Quality.short]

-- coverage: 6.1.124 | indra_forces_avang | Bare Indra yields gavendra and is the unique singleton case among the modeled go junctions.
theorem indra_forces_avang (reg : Register) (q : Quality) (tail : Form) :
    (goForms reg q tail).length = 1 ↔
      q = .i ∧ tail = indraTail ∧
      goForms reg q tail = ["gavendra".toList] := by
  by_cases h : q = .i ∧ tail = indraTail
  · obtain ⟨rfl, rfl⟩ := h
    cases reg <;> decide
  · unfold goForms
    rw [if_neg h]
    split <;> simp_all

/-!
## 125–130

Kāśikā on nityam, Śākalya's shortening and the two environments for
the optional treatment of ī3, together with the teaching summaries.
https://avg-sanskrit.org/sutras/6-1-125.html
https://avg-sanskrit.org/sutras/6-1-128.html
https://avg-sanskrit.org/sutras/6-1-130.html
https://sanskritvidya.com/panini/6/1
For āṅ we take the regular nasalized Vedic reading, leaving exceptional
attested combinations out of scope.
https://www.natarajaguru.com/sutra/?id=61126

Only two padas outside compounds are tested. Pragṛhya is supplied by
analysis. A second word marked upasthita is specifically an anārṣa iti,
not any word beginning with i. Ordinary alternatives here implement
only savarṇadīrgha, guṇa and yaṇ for the indicated vowel pairs.
-/

inductive Duration where
  | short | long | pluta
  deriving DecidableEq, Repr

def citation (q : Quality) : Duration → Form
  | .short => [q.short]
  | .long => [q.long]
  | .pluta => [q.long,'3']

inductive Following where
  | ordinary (first : Quality)
  | upasthita
  deriving DecidableEq

def Following.onset : Following → Quality
  | .ordinary q => q
  | .upasthita => .i

def joined (left right : Quality) : Form :=
  if left = right then [left.long] else
  match left with
  | .a => joinA right
  | .i => ['y',right.short]
  | .u => ['v',right.short]
  | .vocalicR => ['r',right.short]

/-- A hiatus option computed from the phonological classes. Short ṛ
also admits a/ā and homorganic ṛ/ṝ on the left, unlike the first clause. -/
def sakalya (left right : Quality) : Prop :=
  (left ≠ .a ∧ left ≠ right) ∨ right = .vocalicR

instance (left right : Quality) : Decidable (sakalya left right) := by
  unfold sakalya
  infer_instance

/-- Results contain just the junction sounds. We model the normal
retention of pluta and the two exceptions separately from 127–128.
For non-ī pluta before iti we compute only the ordinary joining branch. -/
def boundary (q : Quality) (d : Duration) (pragrhya : Bool)
    (next : Following) : List Form :=
  let r := next.onset
  let keep := citation q d ++ [r.short]
  if pragrhya then [keep]
  else if d = .pluta then
    if q = .i then [keep, joined q r]
    else if next = .upasthita then [joined q r] else [keep]
  else if sakalya q r then [joined q r, [q.short, r.short]]
  else [joined q r]

-- coverage: 6.1.125 | protected_kept | Pragṛhya blocks all modeled vowel changes, and non-ī pluta is preserved before ordinary short vowels.
theorem protected_kept (q r : Quality) (d : Duration) (next : Following) :
    boundary q d true next = [citation q d ++ [next.onset.short]] ∧
    (q ≠ .i → boundary q .pluta false (.ordinary r) = [[q.long,'3',r.short]]) := by
  refine ⟨rfl, ?_⟩
  intro h
  simp [boundary, h, citation, Following.onset]

/-- Tilde after ā represents nasalization, not an independent consonant. -/
def ang (reg : Register) (r : Quality) : Form :=
  if reg = .speech then joinA r else ['ā','̃',r.short]

-- coverage: 6.1.126 | nasal_ang_iff | For āṅ before the four short vowels the two Vedic registers retain both vowels and nasalize ā.
theorem nasal_ang_iff (reg : Register) (r : Quality) :
    ang reg r = ['ā','̃',r.short] ↔ reg ≠ .speech := by
  cases reg <;> cases r <;> decide

-- coverage: 6.1.127 | sakalya_non_r | Before short a, i or u, shortened hiatus is available precisely for a dissimilar ik at a noncompound pada boundary.
theorem sakalya_non_r (q r : Quality) (d : Duration) (hd : d ≠ .pluta) (hr : r ≠ .vocalicR) :
    [q.short,r.short] ∈ boundary q d false (.ordinary r) ↔
      q ≠ .a ∧ q ≠ r := by
  simp only [boundary, Bool.false_eq_true, if_false, hd, Following.onset]
  cases q <;> cases r <;> first | contradiction | decide

-- coverage: 6.1.128 | sakalya_before_r | Short ṛ also licenses shortened hiatus for a and homorganic ṛ alongside ordinary coalescence.
theorem sakalya_before_r (q : Quality) (d : Duration) (hd : d ≠ .pluta) :
    boundary q d false (.ordinary .vocalicR) =
      [joined q .vocalicR, [q.short,'ṛ']] ∧ joined q .vocalicR ≠ [q.short,'ṛ'] := by
  simp only [boundary, Bool.false_eq_true, if_false, hd, Following.onset]
  cases q <;> decide

-- coverage: 6.1.129 | pluta_a_iti | Non-pragṛhya pluta a behaves like ordinary a only before anārṣa iti among the modeled followers.
theorem pluta_a_iti (next : Following) :
    boundary .a .pluta false next = boundary .a .short false next ↔
      next = .upasthita := by
  cases next with
  | ordinary first => cases first <;> decide
  | upasthita => decide

example : boundary .a .pluta false .upasthita = [['e']] ∧
    boundary .a .pluta false (.ordinary .i) = [['ā','3','i']] := by decide

-- coverage: 6.1.130 | pluta_i_choices | Pluta ī admits preservation and a distinct ordinary joining outcome both at anārṣa iti and elsewhere.
theorem pluta_i_choices (next : Following) :
    boundary .i .pluta false next =
      [['ī','3',next.onset.short], joined .i next.onset] ∧
    ['ī','3',next.onset.short] ≠ joined .i next.onset := by
  refine ⟨rfl, ?_⟩
  cases next.onset <;> decide

example : boundary .i .long false (.ordinary .u) = [['y','u'],['i','u']] := by decide
example : boundary .i .long true (.ordinary .u) = [['ī','u']] := by decide
example : boundary .vocalicR .long false (.ordinary .vocalicR) = [['ṝ'],['ṛ','ṛ']] := by decide
example : boundary .i .pluta false .upasthita = [['ī','3','i'],['ī']] := by decide

/-!
## 131–134

Kāśikā on the nominal restriction of div, the two exceptions to 132,
the two attested behaviors of sya, and the metrical condition on sa.
https://avg-sanskrit.org/sutras/6-1-131.html
https://avg-sanskrit.org/sutras/6-1-132.html
https://avg-sanskrit.org/sutras/6-1-133.html
https://avg-sanskrit.org/sutras/6-1-134.html

These are local rewrites. In particular a retained final s is shown
before visarga or other following operations. For bahulam in 133 we
collect the attested loss and retention patterns without predicting
the choice in an individual verse.
-/

inductive Source where
  | nominal | verbal
  deriving DecidableEq

/-- The final v is split off from a candidate v-final form. -/
def vFinal (init : Form) (kind : Source) (padaEnd : Bool) : Form :=
  let finalSound := if kind = .nominal ∧ padaEnd = true ∧ init = ['d','i']
    then 'u' else 'v'
  init ++ [finalSound]

-- coverage: 6.1.131 | div_substitution_iff | Among simple v-final forms only nominal pada-final div receives short u.
theorem div_substitution_iff (init : Form) (kind : Source) (padaEnd : Bool) :
    vFinal init kind padaEnd = init ++ ['u'] ↔
      init = ['d','i'] ∧ kind = .nominal ∧ padaEnd = true := by
  simp [vFinal, and_comm, and_left_comm, and_assoc]

example : vFinal ['d','i'] .nominal true ++ "bhyām".toList = "diubhyām".toList ∧
    'd' :: (joined .i .u ++ "bhyām".toList) = "dyubhyām".toList := by decide
example : vFinal ['d','i'] .verbal true = "div".toList := by decide

inductive Pronoun where
  | tad | etad | tyad | yad
  deriving DecidableEq, Repr

/-- Masculine nominative singular allomorphs before the remnant s of su.
The k-bearing and negative-compound variants are built on the same form. -/
def base (p : Pronoun) (hasKa neg : Bool) : Form :=
  let stem := match p with
    | .tad => ['s','a']
    | .etad => ['e','ṣ','a']
    | .tyad => ['s','y','a']
    | .yad => ['y','a']
  let privative := if neg then (if p = .etad then ['a','n'] else ['a']) else []
  privative ++ stem ++ (if hasKa then ['k','a'] else [])

/-- A sample of stops, nasals and semivowels as the following sounds.
Any other sound receives no operation from this consonantal fragment. -/
def consonant (c : Char) : Bool := ['d','b','n','v','k','t'].contains c

def suForms (reg : Register) (p : Pronoun) (hasKa neg : Bool) (c : Char) : List Form :=
  let stem := base p hasKa neg
  let lose := stem ++ [c]
  let retain := stem ++ ['s',c]
  if consonant c ∧ hasKa = false ∧ neg = false then
    if p = .etad ∨ p = .tad then [lose]
    else if p = .tyad ∧ reg ≠ .speech then [lose, retain]
    else [retain]
  else [retain]

-- coverage: 6.1.132 | compulsory_su_loss_iff | In the four masculine nominative singular forms only plain etad and tad obligatorily lose su before the sampled consonants.
theorem compulsory_su_loss_iff (reg : Register) (p : Pronoun)
    (hasKa neg : Bool) (c : Char) :
    suForms reg p hasKa neg c = [base p hasKa neg ++ [c]] ↔
      consonant c = true ∧ hasKa = false ∧ neg = false ∧ (p = .etad ∨ p = .tad) := by
  unfold suForms
  dsimp only
  split <;> rename_i h
  · split
    · exact iff_of_true rfl ⟨h.1, h.2.1, h.2.2, by assumption⟩
    · rename_i hp
      split <;> simp [hp]
  · simp only [List.cons.injEq, List.append_cancel_left_eq, and_true]
    constructor
    · intro e
      cases e.2
    · exact fun hh => (h ⟨hh.1, hh.2.1, hh.2.2.1⟩).elim

-- coverage: 6.1.133 | sya_two_variants_iff | Bare sya shows both loss and retention of su only in the modeled Vedic consonant contexts.
theorem sya_two_variants_iff (reg : Register) (c : Char) :
    suForms reg .tyad false false c = [['s','y','a',c], ['s','y','a','s',c]] ↔
      reg ≠ .speech ∧ consonant c = true := by
  cases reg <;> cases hc : consonant c <;> simp [suForms, hc, base]

example : suForms .speech .tad false false 'd' = ["sad".toList] := by decide
example : suForms .speech .etad false false 'd' = ["eṣad".toList] := by decide
example : suForms .speech .tad true false 'd' = ["sakasd".toList] := by decide
example : suForms .speech .etad false true 'd' = ["aneṣasd".toList] := by decide
example : suForms .speech .tad false false 'a' = ["sasa".toList] := by decide

/-- Count vowel nuclei in verse fragments with no diphthong digraphs,
no pluta and no further pending contractions. -/
def nuclei (xs : Form) : Nat :=
  (xs.filter (fun c => ['a','ā','i','ī','u','ū','ṛ','ṝ','ḷ','e','o'].contains c)).length

theorem nuclei_append (xs ys : Form) : nuclei (xs ++ ys) = nuclei xs + nuclei ys := by
  simp [nuclei]

/-- Only sas before i, in a verse pāda. Losing s enables guṇa, changing
two vowel nuclei into one. The left and right material excludes sas and i. -/
def contracted (left right : Form) : Form := left ++ ('s' :: joined .a .i) ++ right
def uncontracted (left right : Form) : Form := left ++ ['s','a','s','i'] ++ right

def metricalSa (target : Nat) (left right : Form) : Form :=
  if nuclei (contracted left right) = target then contracted left right
  else uncontracted left right

-- coverage: 6.1.134 | sa_meter_iff | In a verse with sas before i the contracted se occurs exactly when one nucleus completes the required count.
theorem sa_meter_iff (target : Nat) (left right : Form) :
    metricalSa target left right = contracted left right ↔
    target = nuclei left + nuclei right + 1 := by
  have hc : nuclei (contracted left right) = nuclei left + 1 + nuclei right := by
    rw [contracted, nuclei_append, nuclei_append]
    rfl
  have hu : nuclei (uncontracted left right) = nuclei left + 2 + nuclei right := by
    rw [uncontracted, nuclei_append, nuclei_append]
    rfl
  unfold metricalSa
  split
  · exact iff_of_true rfl (by omega)
  · refine iff_of_false ?_ (by omega)
    intro h
    rw [h] at hu
    omega

/-- The sed u rājā example cited in the Kāśikā. -/
example : metricalSa 11 [] "durājākṣayaticarṣaṇīnām".toList =
    "sedurājākṣayaticarṣaṇīnām".toList := by decide
example : metricalSa 2 [] ['v','a'] = "seva".toList ∧
    metricalSa 3 [] ['v','a'] = "sasiva".toList := by decide

/-!
## 135–140

The scope of suṭ is instantiated for 137–140 only. The rule numbering
and the three-preverb reading in 137–138 follow the supplied text and
Kāśikā. Some editions treat 136 as vārttikas. The supplied gap is
morphologically identified, so a reduplicative syllable can contain
arbitrary sounds. The verb is segmented immediately after its initial k.
We show the inserted s before any anusvāra, ṣatva, or other later changes.

* Placement and the two transparent interveners
  https://sanskritvidya.com/hi/panini/6/1/135
  https://ashtadhyayi.com/sutraani/6/1/136
* Three preverbs in the ornamentation and aggregation contexts
  https://ashtadhyayi.github.io/sutra-details/?sutra=6.1.137
  https://www.bhagavadgita.org.in/panini/6/1/138
* Prakriyākaumudī on the extra senses with upa, and Kāśikā on 140
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/prakriyA-kaumudI/sarva-prastutiH/11/
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.140.htm
-/

inductive Preverb where
  | sam | pari | upa | pra
  deriving DecidableEq

def Preverb.sounds : Preverb → Form
  | .sam => ['s','a','m']
  | .pari => ['p','a','r','i']
  | .upa => ['u','p','a']
  | .pra => ['p','r','a']

inductive Gap where
  | adjacent
  | augment
  | reduplication (first : Char) (more : Form)
  | unrelated (first : Char) (more : Form)
  deriving DecidableEq

def Gap.sounds : Gap → Form
  | .adjacent => []
  | .augment => ['a']
  | .reduplication x xs | .unrelated x xs => x :: xs

def Gap.transparent : Gap → Bool
  | .unrelated .. => false
  | _ => true

inductive Verb where
  | karoti | kirati
  deriving DecidableEq

inductive Sense where
  | ornamentation | aggregation
  | pratiyatna | vaikrta | vakyadhyahara
  | cutting | other
  deriving DecidableEq

/-- Semantic and lexical triggers, independent of the insertion point. -/
def trigger (p : Preverb) (v : Verb) (m : Sense) : Bool :=
  match v, m with
  | .karoti, .ornamentation | .karoti, .aggregation => decide (p ≠ .pra)
  | .karoti, .pratiyatna | .karoti, .vaikrta | .karoti, .vakyadhyahara
  | .kirati, .cutting => decide (p = .upa)
  | _, _ => false

def lead (p : Preverb) (g : Gap) : Form := p.sounds ++ g.sounds

def sut (p : Preverb) (g : Gap) (v : Verb) (m : Sense) (tail : Form) : Form :=
  lead p g ++ if g.transparent && trigger p v m then 's' :: 'k' :: tail else 'k' :: tail

-- coverage: 6.1.135 | sut_position | Within 137–140 a changed form keeps everything before the verb intact and adds just s immediately before k.
theorem sut_position (p : Preverb) (g : Gap) (v : Verb) (m : Sense) (tail : Form) :
    let before := lead p g
    let plain := before ++ ('k' :: tail)
    let out := sut p g v m tail
    out.take before.length = before ∧
      (out ≠ plain → out.drop before.length = 's' :: 'k' :: tail ∧
        out.length = plain.length + 1) := by
  dsimp only [sut]
  split <;> simp [Nat.add_assoc]

theorem insertion_iff (p : Preverb) (g : Gap) (v : Verb) (m : Sense) (tail : Form) :
    sut p g v m tail = lead p g ++ ('s' :: 'k' :: tail) ↔
      g.transparent = true ∧ trigger p v m = true := by
  unfold sut
  split <;> simp_all

-- coverage: 6.1.136 | interveners_preserved | Inserting aṭ or a reduplicative syllable leaves the entire post-gap result unchanged, including any suṭ.
theorem interveners_preserved (p : Preverb) (v : Verb) (m : Sense) (tail : Form)
    (x : Char) (xs : Form) :
    let direct := (sut p .adjacent v m tail).drop p.sounds.length
    (sut p .augment v m tail).drop p.sounds.length = 'a' :: direct ∧
    (sut p (.reduplication x xs) v m tail).drop p.sounds.length = (x :: xs) ++ direct := by
  simp [sut, lead, Gap.sounds, Gap.transparent, List.append_assoc]

-- coverage: 6.1.137 | ornamentation_iff | In ornamentation only karoti with sam, pari or upa and an admissible gap gets suṭ.
theorem ornamentation_iff (p : Preverb) (g : Gap) (v : Verb) (tail : Form) :
    sut p g v .ornamentation tail = lead p g ++ ('s' :: 'k' :: tail) ↔
      g.transparent = true ∧ (p = .sam ∨ p = .pari ∨ p = .upa) ∧ v = .karoti := by
  rw [insertion_iff]
  cases p <;> cases v <;> simp [trigger]

-- coverage: 6.1.138 | aggregation_iff | Aggregation inherits all three preverbs and the karoti restriction from ornamentation.
theorem aggregation_iff (p : Preverb) (g : Gap) (v : Verb) (tail : Form) :
    sut p g v .aggregation tail = lead p g ++ ('s' :: 'k' :: tail) ↔
      g.transparent = true ∧ (p = .sam ∨ p = .pari ∨ p = .upa) ∧ v = .karoti := by
  rw [← ornamentation_iff]
  cases v <;> rfl

-- coverage: 6.1.139 | extra_senses_iff | For pratiyatna, vaikṛta and vākyādhyāhāra the insertion is restricted to upa plus karoti.
theorem extra_senses_iff (p : Preverb) (g : Gap) (v : Verb) (m : Sense) (tail : Form)
    (hm : m ∈ [Sense.pratiyatna, .vaikrta, .vakyadhyahara]) :
    sut p g v m tail = lead p g ++ ('s' :: 'k' :: tail) ↔
      g.transparent = true ∧ p = .upa ∧ v = .karoti := by
  rw [insertion_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> cases v <;> simp [trigger]

-- coverage: 6.1.140 | cutting_iff | In the cutting context upa is retained as a condition but the target changes to kirati.
theorem cutting_iff (p : Preverb) (g : Gap) (v : Verb) (tail : Form) :
    sut p g v .cutting tail = lead p g ++ ('s' :: 'k' :: tail) ↔
      g.transparent = true ∧ p = .upa ∧ v = .kirati := by
  rw [insertion_iff]
  cases v <;> simp [trigger]

example : sut .sam .augment .karoti .ornamentation "arot".toList =
    "samaskarot".toList := by decide
example : sut .pari (.reduplication 'c' ['a']) .karoti .aggregation "āra".toList =
    "paricaskāra".toList := by decide
example : sut .pari (.unrelated 'c' ['a']) .karoti .aggregation "āra".toList =
    "paricakāra".toList := by decide
example : sut .upa .adjacent .kirati .cutting "āram".toList =
    "upaskāram".toList := by decide

end Panini.Batch.B129
