import Panini.RuleExact
import Panini.Certified.Retention
import Panini.Certified.Technical

/-!
# Local instructions in 1.2

These are adjudications of one grammatical step on analysed input.
A local permission can have further competitors. A negative answer
does not itself assign a different output. The reading is the Kāśikā
on the numbered text, with particular choices indicated below.

## The end of the kit section

The affix identity, its actual initial augment and the Śivasūtra
inventory use the conventions of Retention. A request concerns the
effective kit status for this affix. Thus an option offers kit and
non-kit, whether the initial state comes from a marker or from the
default prohibition. The indicator is never a new pronounced segment.

The immediately preceding constituent is supplied, with none for an
intervening non-root or an absent predecessor. Upadeśa entries in the
lexical tests follow Nyāsa. They remain distinct from homophones.
The segment list is the root before tripādī assimilation. Long and
short savarṇa are represented by the same Śivasūtra vowel. See Nyāsa
on 1.2.21 for the reading of t as facilitating pronunciation. The
śap class is a fact about the root's present formation. There is no
claim that śap intervenes between the root and the niṣṭhā suffix.
-/

namespace Panini.Certified.WordIdentity

open Retention (Suffix Initial)

inductive Lexeme where
  | mrs | pung | vanc | lunc | rt | trs | krs | other
  deriving DecidableEq

structure Verb where
  entry : Lexeme
  phonemes : List Sound
  forbearance : Bool := false
  sapClass : Bool := false

inductive Use where
  | event | inception | other
  deriving DecidableEq

inductive Status where
  | kit | nonKit
  deriving DecidableEq

structure Request where
  preceding : Option Verb
  suffix : Suffix
  onset : Initial
  use : Use
  result : Status

def answer (suffixes : List Suffix) (test : Verb → Use → Bool)
    (both : Bool) (q : Request) : Bool :=
  let actions : List Status := if both then [.kit,.nonKit] else [.nonKit]
  (if q.onset == .itAugment && suffixes.contains q.suffix &&
      q.preceding.any (test · q.use) then actions else []).contains q.result

def After (q : Request) (p : Verb → Prop) :=
  ∃ r, q.preceding = some r ∧ p r

private theorem answer_iff (xs : List Suffix) (test : Verb → Use → Bool)
    (both : Bool) (q : Request) :
    answer xs test both q = true ↔ q.onset = .itAugment ∧ q.suffix ∈ xs ∧
      After q (fun r => test r q.use = true) ∧ (both = true ∨ q.result = .nonKit) := by
  have eff : q.preceding.any (test · q.use) = true ↔
      After q (fun r => test r q.use = true) := by
    cases h : q.preceding <;> simp [After, h]
  unfold answer
  split <;> cases both <;> cases h : q.result <;> simp_all [and_assoc]

def nistha : List Suffix := [.kta,.ktavatu]
def Nistha (q : Request) : Prop := q.suffix = .kta ∨ q.suffix = .ktavatu

def bear (r : Verb) (_ : Use) := r.entry == .mrs && r.forbearance

def bearSpec (q : Request) :=
  q.onset = .itAugment ∧ Nistha q ∧
    After q (fun r => r.entry = .mrs ∧ r.forbearance = true) ∧ q.result = .nonKit

private def mrs : Verb := ⟨.mrs,[.m,.«ṛ»,.«ṣ»],true,false⟩

-- coverage: 1.2.20 | exactBear | Both niṣṭhā affixes with iṭ lose kit after mṛṣ in the forbearance sense alone.
-- reading: 1.2.20 | exactBear | Kāśikā and Nyāsa retain the prohibition, seṭ and niṣṭhā, excluding uses such as apamṛṣita. | Immediately preceding root identity and sense, effective augment and affix. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.20.htm
theorem exactBear : RuleExact "1.2.20" (answer nistha bear false) bearSpec := by
  constructor
  · intro q
    simp [answer_iff, nistha, bear, After, bearSpec, Nistha]
  · exact ⟨⟨some mrs,.kta,.itAugment,.other,.nonKit⟩, by decide⟩
  · exact ⟨⟨some {mrs with forbearance := false},.kta,.itAugment,.other,.nonKit⟩,
      by decide⟩

def penult (test : Sound → Bool) (last : Sound → Bool) (r : Verb) :=
  match r.phonemes.reverse with
  | z :: x :: _ => test x && last z
  | _ => false

def EndPair (p t : Sound → Prop) (r : Verb) :=
  ∃ xs x z, r.phonemes = xs ++ [x,z] ∧ p x ∧ t z

private theorem penult_iff (b c : Sound → Bool) (p t : Sound → Prop)
    (hb : ∀ sym, b sym = true ↔ p sym) (hc : ∀ sym, c sym = true ↔ t sym) (r : Verb) :
    penult b c r = true ↔ EndPair p t r := by
  constructor
  · unfold penult
    split
    · rename_i z x xs e
      intro h
      simp only [Bool.and_eq_true,hb,hc] at h
      exact ⟨xs.reverse,x,z,by simpa using (congrArg List.reverse e), h⟩
    · simp
  · rintro ⟨xs,x,z,h,a,d⟩
    simp [penult,h,hb,hc,a,d]

def action (r : Verb) (u : Use) :=
  r.sapClass && penult (· == .u) (fun _ => true) r && [Use.event,.inception].contains u

def actionSpec (q : Request) :=
  q.onset = .itAugment ∧ Nistha q ∧
    After q (fun r => r.sapClass = true ∧ EndPair (· = .u) (fun _ => True) r ∧
      (q.use = .event ∨ q.use = .inception)) ∧ (q.result = .kit ∨ q.result = .nonKit)

private def dyut : Verb := ⟨.other,[.d,.y,.u,.t],false,true⟩

-- coverage: 1.2.21 | exactAction | For a śap-class root with u penultimate, seṭ niṣṭhā in bhāva or ādikarman permits either kit status.
-- reading: 1.2.21 | exactAction | Kāśikā restricts the option by vyavasthitavibhāṣā to śap roots. Nyāsa includes agent kta referring to inception and treats t as a pronunciation aid. | Root class and pre-change phonemes, meaning of the formation, affix and augment. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.21.htm
theorem exactAction : RuleExact "1.2.21" (answer nistha action true) actionSpec := by
  constructor
  · intro q
    have p := penult_iff (· == .u) (fun _ => true) (· = .u) (fun _ => True)
      (fun _ => by simp) (fun _ => by simp)
    cases h : q.result <;>
      simp [answer_iff, nistha, Nistha, action, actionSpec, h, After, p, and_assoc]
  · exact ⟨⟨some dyut,.kta,.itAugment,.inception,.kit⟩, by decide⟩
  · exact ⟨⟨some ⟨.other,[.g,.u,.dh],false,false⟩,.kta,.itAugment,.event,.nonKit⟩,
      by decide⟩

def purify (r : Verb) (_ : Use) := r.entry == .pung

def purifySpec (q : Request) :=
  q.onset = .itAugment ∧ (q.suffix = .ktva ∨ Nistha q) ∧
    After q (fun r => r.entry = .pung) ∧ q.result = .nonKit

-- coverage: 1.2.22 | exactPurify | Seṭ niṣṭhā and ktvā following pūṅ are unconditionally non-kit.
-- reading: 1.2.22 | exactPurify | Kāśikā ends the previous option. Ktvā agrees with 1.2.18 and is repeated to continue into the next rules. | Distinct root pūṅ, immediate junction and actual iṭ including the selection under 7.2.51. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.22.htm
theorem exactPurify : RuleExact "1.2.22" (answer (.ktva :: nistha) purify false)
    purifySpec := by
  constructor
  · intro q
    simp [answer_iff, nistha, Nistha, purify, purifySpec, After]
  · exact ⟨⟨some ⟨.pung,[.p,.u],false,false⟩,.ktavatu,.itAugment,.other,.nonKit⟩,
      by decide⟩
  · exact ⟨⟨some ⟨.pung,[.p,.u],false,false⟩,.ktva,.itAugment,.other,.kit⟩, by decide⟩

/-! In 23–25 the test is now only for ktvā. Nyāsa at 23 cites
gunph in its form before conversion of n to a labial nasal. The test
at 24 is on the three roots themselves, including the sūtra root ṛt
without intervening īyaṅ. -/

def Choice (q : Request) := q.result = .kit ∨ q.result = .nonKit

def BothKtva (p : Verb → Prop) (q : Request) :=
  q.onset = .itAugment ∧ q.suffix = .ktva ∧ After q p ∧ Choice q

private theorem option_iff (f : Verb → Bool) (p : Verb → Prop)
    (h : ∀ r, f r = true ↔ p r) (q : Request) :
    answer [.ktva] (fun r _ => f r) true q = true ↔ BothKtva p q := by
  cases e : q.result <;> simp [answer_iff, After, Choice, BothKtva, h, e]

def nasal (r : Verb) := penult (· == .n) [Sound.th,.ph].contains r

def Nasal (r : Verb) := EndPair (· = .n) (fun z => z = .th ∨ z = .ph) r

-- coverage: 1.2.23 | exactNasal | Seṭ ktvā after a root with n penultimate and final th or ph has both kit statuses.
-- reading: 1.2.23 | exactNasal | Kāśikā drops niṣṭhā. Nyāsa supplies the lexical n reading before nasal assimilation. | Underlying root sounds in order, immediate contact, suffix identity and iṭ. | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.23.htm
theorem exactNasal : RuleExact "1.2.23" (answer [.ktva] (fun r _ => nasal r) true)
    (BothKtva Nasal) := by
  let r : Verb := ⟨.other,[.g,.u,.n,.ph],false,false⟩
  constructor
  · exact option_iff nasal Nasal
      (penult_iff _ _ _ _ (fun _ => by simp) (fun _ => by simp))
  · exact ⟨⟨some r,.ktva,.itAugment,.other,.kit⟩, by decide +revert⟩
  · exact ⟨⟨some r,.kta,.itAugment,.other,.kit⟩, by decide +revert⟩

def entryIn (xs : List Lexeme) (r : Verb) := xs.contains r.entry

def Bend (r : Verb) := r.entry = .vanc ∨ r.entry = .lunc ∨ r.entry = .rt

-- coverage: 1.2.24 | exactBend | Permit both kit statuses of seṭ ktvā immediately after vañc, luñc or ṛt.
-- reading: 1.2.24 | exactBend | Nyāsa identifies vañcu pralambhane, luñc apanayane and the sūtra root ṛt itself, inheriting vā. | Lexical entry at the junction after any īyaṅ choice, actual ktvā and augment status. | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.24.htm
theorem exactBend : RuleExact "1.2.24"
    (answer [.ktva] (fun r _ => entryIn [.vanc,.lunc,.rt] r) true) (BothKtva Bend) := by
  let r : Verb := ⟨.vanc,[.v,.a,.n,.c],false,false⟩
  constructor
  · exact option_iff (entryIn [.vanc,.lunc,.rt]) Bend (fun _ => by simp [entryIn,Bend])
  · exact ⟨⟨some r,.ktva,.itAugment,.other,.kit⟩, by decide +revert⟩
  · exact ⟨⟨some r,.ktva,.ordinary .t,.other,.kit⟩, by decide +revert⟩

def Kasyapa (r : Verb) := r.entry = .trs ∨ r.entry = .mrs ∨ r.entry = .krs

def tradition := answer [.ktva] (fun r _ => entryIn [.trs,.mrs,.krs] r) true

-- coverage: 1.2.25 | exactKasyapa | Seṭ ktvā immediately after tṛṣ, mṛṣ and kṛś permits either kit status.
-- reading: 1.2.25 | exactKasyapa | Kāśikā and Nyāsa take Kāśyapa as honorific, with vā inherited. The restriction to forbearance at 20 is absent. | Lexical entries ñitṛṣā, mṛṣ and kṛś, following affix and actual iṭ. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.25.htm
theorem exactKasyapa : RuleExact "1.2.25" tradition (BothKtva Kasyapa) := by
  constructor
  · exact option_iff (entryIn [.trs,.mrs,.krs]) Kasyapa (fun _ => by simp [entryIn,Kasyapa])
  · exact ⟨⟨some mrs,.ktva,.itAugment,.other,.kit⟩, by decide⟩
  · exact ⟨⟨some mrs,.ktavatu,.itAugment,.other,.kit⟩, by decide⟩

/-- The default negative directive on this very affix is compatible
with the local reinstatement of the positive option. -/
theorem additionalBranch (q : Request) (h : After q Kasyapa)
    (base : Retention.suppress ⟨[],q.suffix,q.onset,.suppressK,[],[],none⟩ = true) :
    tradition {q with result := .kit} = true ∧
      tradition {q with result := .nonKit} = true := by
  obtain ⟨s,i,_⟩ := (Retention.exactLoss.iff_spec _).mp base
  exact ⟨(exactKasyapa.iff_spec _).mpr ⟨i,s,h,.inl rfl⟩,
    (exactKasyapa.iff_spec _).mpr ⟨i,s,h,.inr rfl⟩⟩

def ralTest (r : Verb) :=
  r.phonemes.head?.any Retention.hal &&
    penult [Sound.u,.i].contains (decode .r 14).contains r

def RalShape (r : Verb) :=
  (∃ x rest, r.phonemes = x :: rest ∧ Retention.consonant x) ∧
    EndPair (fun x => x = .u ∨ x = .i)
      (fun z => Retention.consonant z ∧ z ≠ .y ∧ z ≠ .v) r

private theorem ral_iff (r : Verb) : ralTest r = true ↔ RalShape r := by
  have initial (x : Sound) : Retention.hal x = true ↔ Retention.consonant x := by
    unfold Retention.consonant
    cases x <;> decide
  have finalSound (x : Sound) : (decode .r 14).contains x = true ↔
      Retention.consonant x ∧ x ≠ .y ∧ x ≠ .v := by
    unfold Retention.consonant
    cases x <;> decide
  rw [ralTest, RalShape, Bool.and_eq_true]
  apply and_congr
  · cases e : r.phonemes <;> simp [initial]
  · exact penult_iff _ _ _ _ (fun _ => by simp) finalSound r

def ralSpec (q : Request) :=
  q.onset = .itAugment ∧ (q.suffix = .san ∨ q.suffix = .ktva) ∧
    After q RalShape ∧ Choice q

-- coverage: 1.2.26 | exactRal | Both seṭ san and seṭ ktvā can be kit or non-kit after a consonant-initial ral-final root with i or u penultimate.
-- reading: 1.2.26 | exactRal | Kāśikā's local positive option for both suffixes before competition. Nyāsa's inferred inhibition at 1.2.23 is separate. | Root sequence by Śivasūtra representatives, affix and actual iṭ before subsequent changes. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.26.htm
theorem exactRal : RuleExact "1.2.26"
    (answer [.san,.ktva] (fun r _ => ralTest r) true) ralSpec := by
  constructor
  · intro q
    cases e : q.result <;> simp [answer_iff, ralSpec, After, Choice, e, ral_iff]
  · exact ⟨⟨some dyut,.san,.itAugment,.other,.kit⟩, by decide⟩
  · exact ⟨⟨some ⟨.other,[.i,.«ṣ»],false,false⟩,.san,.itAugment,.other,.kit⟩,
      by decide⟩

/-! ## Stem shortening

A junction is supplied at actual prātipadika level. Its classification
distinguishes an already inflected word and a single replacement shared
by the stem and the external ending. Even final position by attribution
does not include such a joint vowel in 47. Durations are in half-mātrās.
The payload here is segment quality and duration before any further
accent or sandhi operations.

The last member's grammatical subordination to this stem in 48 is
distinct from the incidental role of the feminine meaning in 49. See
Bālamanoramā at the two rules. An optional feminine analysis records
the entire affix and its own base at that step, so its removal is
independent of the number of sounds in the suffix. Non-feminine
analyses leave this field empty even for inherently feminine nouns.
-/

open Batch.B063 (Count)

inductive Gender where
  | masc | fem | neuter
  deriving DecidableEq

inductive Loss where
  | luk | slu | lup | overt
  deriving DecidableEq

inductive Stage where
  | stem | joinedWithEnding | word | other
  deriving DecidableEq

inductive Terminal where
  | go | goni | suci | other
  deriving DecidableEq

structure Segment where
  sound : Sound
  duration : Nat
  deriving DecidableEq

structure Feminine where
  affix : String
  base : List Segment
  incidental : Bool

structure Stem where
  stage : Stage
  gender : Gender
  front : List Segment
  last : Segment
  member : Terminal := .other
  subordinate : Bool := false
  feminine : Option Feminine := none
  following : Option (Bool × Loss) := none

inductive Edit where
  | short (segments : List Segment)
  | luk (affix : String) (base : List Segment)
  | replaceI (segments : List Segment)
  deriving DecidableEq

structure EditQuery where
  stem : Stem
  output : Edit

/-- The four compound vowels use the 1.1.48 selector. All other
vowels retain their quality. A final consonant leaves no locus. -/
def shorten (sym : Sound) :=
  if Retention.hal sym then []
  else if (decode .e 4).contains sym then Technical.selectShort sym
  else [sym]

def Nearest (sym dst : Sound) :=
  (sym ∈ [Sound.a,.i,.u,.«ṛ»,.«ḷ»] ∧ dst = sym) ∨
  ((sym = .e ∨ sym = .ai) ∧ dst = .i) ∨ ((sym = .o ∨ sym = .au) ∧ dst = .u)

private theorem nearest_iff (sym dst : Sound) : dst ∈ shorten sym ↔ Nearest sym dst := by
  have h (x : Sound) : shorten x =
      if x ∈ [Sound.a,.i,.u,.«ṛ»,.«ḷ»] then [x]
      else if x = .e ∨ x = .ai then [.i] else if x = .o ∨ x = .au then [.u] else [] := by
    cases x <;> decide +kernel
  rw [h]
  cases sym <;> simp [Nearest]

def shortenWhen (test : Stem → Bool) (q : EditQuery) :=
  let x := q.stem
  let variants := (shorten x.last.sound).map fun sym => Edit.short (x.front ++ [⟨sym,2⟩])
  x.stage == .stem && test x && variants.contains q.output

def Shortened (q : EditQuery) :=
  ∃ sym, Nearest q.stem.last.sound sym ∧
    q.output = .short (q.stem.front ++ [⟨sym,2⟩])

private theorem shorten_iff (test : Stem → Bool) (q : EditQuery) :
    shortenWhen test q = true ↔ q.stem.stage = .stem ∧ test q.stem = true ∧ Shortened q := by
  simp only [shortenWhen,Shortened,List.contains_iff_mem,List.mem_map,nearest_iff,
    Bool.and_eq_true, beq_iff_eq, and_assoc]
  apply and_congr_right'
  apply and_congr_right'
  exact exists_congr fun _ => and_congr_right' eq_comm

def neuterSpec (q : EditQuery) :=
  q.stem.stage = .stem ∧ q.stem.gender = .neuter ∧ Shortened q

private def rich : Stem := ⟨.stem,.neuter,[⟨.a,2⟩,⟨.t,1⟩,⟨.i,2⟩,⟨.r,1⟩],⟨.ai,4⟩,
  .other,false,none,none⟩

-- coverage: 1.2.47 | exactNeuter | Give the actual last vowel of a vowel-final neuter prātipadika its short counterpart, preserving everything before it.
-- reading: 1.2.47 | exactNeuter | Kāśikā and Nyāsa exclude a joint replacement with an external affix. Compound vowels follow 1.1.48. | Stem stage, gender and arbitrary segment sequence in half-mātrās. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.47.htm
-- connects: Panini.Certified.Technical | Panini.Certified.Retention | exactNeuter | Use the compound vowel selector and consonant recognizer in the stem edit.
theorem exactNeuter : RuleExact "1.2.47" (shortenWhen (·.gender == .neuter)) neuterSpec := by
  constructor
  · intro q
    simp [shorten_iff, neuterSpec]
  · exact ⟨⟨rich,.short (rich.front ++ [⟨.i,2⟩])⟩, by decide⟩
  · exact ⟨⟨{rich with stage := .joinedWithEnding},.short (rich.front ++ [⟨.i,2⟩])⟩,
      by decide⟩

def minor (s : Stem) := s.subordinate && (s.member == .go || s.feminine.isSome)

def minorSpec (q : EditQuery) :=
  q.stem.stage = .stem ∧ q.stem.subordinate = true ∧
    (q.stem.member = .go ∨ ∃ a, q.stem.feminine = some a) ∧ Shortened q

-- coverage: 1.2.48 | exactMinor | Shorten the final vowel of a stem ending in subordinate go or a subordinate member bearing a feminine affix.
-- reading: 1.2.48 | exactMinor | Kāśikā's sūtra before the īyas supplement. Bālamanoramā takes technical upasarjana and strī covers affixes under 4.1.3. | Stem classification, identity and status of its last member, suffix analysis and sounds. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.48.htm
theorem exactMinor : RuleExact "1.2.48" (shortenWhen minor) minorSpec := by
  let citrag := [Segment.mk .c 1,⟨.i,2⟩,⟨.t,1⟩,⟨.r,1⟩,⟨.a,2⟩,⟨.g,1⟩]
  let go : Stem := {stage := .stem, gender := .masc, front := citrag, last := ⟨.o,4⟩,
                    member := .go, subordinate := true}
  constructor
  · intro q
    simp [shorten_iff, minor, minorSpec, Option.isSome_iff_exists, and_assoc]
  · exact ⟨⟨go,.short (citrag ++ [⟨.u,2⟩])⟩, by decide +revert⟩
  · exact ⟨⟨{go with subordinate := false},.short (citrag ++ [⟨.u,2⟩])⟩, by decide +revert⟩

/-- A true first component in following means the suffix is taddhita.
A sup with luk is therefore a distinct case. -/
def disappear (s : Stem) : Option Feminine :=
  if s.following == some (true,.luk) then s.feminine.filter Feminine.incidental else none

def Affected (s : Stem) (a : Feminine) :=
  s.following = some (true,.luk) ∧ s.feminine = some a ∧ a.incidental = true

private theorem disappear_iff (s : Stem) (a : Feminine) :
    disappear s = some a ↔ Affected s a := by
  by_cases e : s.following = some (true,.luk) <;>
    simp [disappear, Affected, e]

def erase (q : EditQuery) :=
  (disappear q.stem).any fun a => q.output == .luk a.affix a.base

def eraseSpec (q : EditQuery) :=
  ∃ a, Affected q.stem a ∧ q.output = .luk a.affix a.base

private def basket : Stem :=
  let root := [Segment.mk .p 1,⟨.a,2⟩,⟨.«ñ»,1⟩,⟨.c,1⟩,⟨.a,2⟩,⟨.g,1⟩,⟨.o,4⟩,⟨.«ṇ»,1⟩]
  {stage := .stem, gender := .masc, front := root, last := ⟨.i,4⟩, member := .goni,
   subordinate := true, feminine := some ⟨"ṅīṣ",root ++ [⟨.a,2⟩],true⟩,
   following := some (true,.luk)}

-- coverage: 1.2.49 | exactErase | Apply luk to the subordinate feminine affix in the presence of taddhita-luk, with the original base preserved.
-- reading: 1.2.49 | exactErase | Bālamanoramā takes subordination in the semantic sense here, before the more specific short i provision. | Identified strī suffix and its base, semantic role, next affix class and kind of elision. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.49.htm
theorem exactErase : RuleExact "1.2.49" erase eraseSpec := by
  constructor
  · intro q
    simp only [erase,eraseSpec,← disappear_iff]
    cases h : disappear q.stem <;> simp
  · exact ⟨⟨basket,.luk "ṅīṣ" (basket.front ++ [⟨.a,2⟩])⟩, by decide⟩
  · exact ⟨⟨{basket with following := some (false,.luk)},
      .luk "ṅīṣ" (basket.front ++ [⟨.a,2⟩])⟩, by decide⟩

def restoreI (q : EditQuery) :=
  (disappear q.stem).isSome && [Terminal.goni,.suci].contains q.stem.member &&
    q.stem.last == ⟨.i,4⟩ && q.output == .replaceI (q.stem.front ++ [⟨.i,2⟩])

def restoreSpec (q : EditQuery) :=
  (∃ a, Affected q.stem a) ∧ (q.stem.member = .goni ∨ q.stem.member = .suci) ∧
    q.stem.last = ⟨.i,4⟩ ∧ q.output = .replaceI (q.stem.front ++ [⟨.i,2⟩])

-- coverage: 1.2.50 | exactRestore | Replace final ī with short i for goṇī and sūcī where taddhita-luk would delete the feminine suffix.
-- reading: 1.2.50 | exactRestore | Kāśikā with Nyāsa's yogavibhāga restricted to sūcī in addition to the stated goṇī. | Lexical final member, feminine derivation, semantic subordination, following taddhita treatment and pre-final sounds. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.50.htm
theorem exactRestore : RuleExact "1.2.50" restoreI restoreSpec := by
  constructor
  · intro q
    simp [restoreI,restoreSpec,Option.isSome_iff_exists,disappear_iff,and_assoc]
  · exact ⟨⟨basket,.replaceI (basket.front ++ [⟨.i,2⟩])⟩, by decide⟩
  · exact ⟨⟨basket,.luk "ṅīṣ" (basket.front ++ [⟨.a,2⟩])⟩, by decide⟩

/-! ## Agreement under lup

We formalize the older prescriptions discussed in 51 and 52, before
the arguments for dispensing with them in 53–57. For the inherited
features we include the two partial transfers of the vārttikas in
Kāśikā at 51. For the scope of 52 we include the human exception.
Bālamanoramā spells out all three at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.52.htm .

The two independently supplied pairs are the properties of the base's
referent and of the affix's referent before transfer. Either can be
the head of a different agreement relation. No other property such
as botanical kind is copied. The class inputs are the traditional
harītakyādi and khalatikādi derivational classes in those vārttikas.
-/

structure Features where
  gender : Gender
  number : Count
  deriving DecidableEq

inductive Group where
  | haritakyadi | khalatikadi | other
  deriving DecidableEq

structure Lup where
  treatment : Loss
  basis : Features
  denoted : Features
  group : Group
  human : Bool

def inheritPair (l : Lup) : Option Features :=
  if l.treatment != .lup then none else
  match l.group with
  | .haritakyadi => some {l.denoted with gender := l.basis.gender}
  | .khalatikadi => some {l.denoted with number := l.basis.number}
  | .other => some l.basis

def Transfer (l : Lup) (v : Features) :=
  l.treatment = .lup ∧
    v.gender = (if l.group = .khalatikadi then l.denoted.gender else l.basis.gender) ∧
    v.number = (if l.group = .haritakyadi then l.denoted.number else l.basis.number)

private theorem pair_iff (l : Lup) (v : Features) : inheritPair l = some v ↔ Transfer l v := by
  cases v
  cases l with
  | mk t b d g h =>
    cases b
    cases d
    cases t <;> cases g <;> simp [inheritPair,Transfer] <;>
      exact and_congr eq_comm eq_comm

def transferHead (q : Lup × Features) := inheritPair q.1 == some q.2

private def pancala : Lup := ⟨.lup,⟨.masc,.pl⟩,⟨.masc,.sg⟩,.other,false⟩
private def fruit : Lup := ⟨.lup,⟨.fem,.sg⟩,⟨.neuter,.pl⟩,.haritakyadi,false⟩

-- coverage: 1.2.51 | exactTransfer | Transfer gender and number under lup, only gender for harītakyādi and only number for khalatikādi.
-- reading: 1.2.51 | exactTransfer | Kāśikā on the earlier teachers' rule with the two named vārttikas. Luk and ślu do not trigger this transfer. | Affix treatment, classification in the two traditional groups and independently analysed features of both referents. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.51.htm
theorem exactTransfer : RuleExact "1.2.51" transferHead (fun q => Transfer q.1 q.2) := by
  constructor
  · intro q
    rw [transferHead, beq_iff_eq, pair_iff]
  · exact ⟨(fruit,⟨.fem,.pl⟩), by decide⟩
  · exact ⟨(fruit,⟨.fem,.sg⟩), by decide⟩

inductive Link where
  | quality | classNoun | unrelated
  deriving DecidableEq

structure Qualifier where
  controller : Lup
  path : List Link
  result : Features

/-- The path includes the target itself. Once a jāti intervenes,
no later dependent along that path receives features from the lup
controller on this ground. -/
def carry : Option Features → List Link → Option Features
  | f, [] => f
  | f, .quality :: more => carry f more
  | _, _ => none

def transferAttribute (q : Qualifier) :=
  !q.path.isEmpty && !q.controller.human &&
    carry (inheritPair q.controller) q.path == some q.result

def attributeSpec (q : Qualifier) :=
  q.path ≠ [] ∧ q.controller.human = false ∧ Transfer q.controller q.result ∧
    ∀ x ∈ q.path, x = .quality

private theorem carry_iff (f : Option Features) (path : List Link) (v : Features) :
    carry f path = some v ↔ f = some v ∧ ∀ x ∈ path, x = .quality := by
  induction path with
  | nil => simp [carry]
  | cons x xs ih => cases x <;> simp [carry,ih]

-- coverage: 1.2.52 | exactAttribute | Extend the lup features to qualifying words unless a class expression intervenes or human lup applies.
-- reading: 1.2.52 | exactAttribute | Kāśikā and Nyāsa include the indirect jāti exclusion. The stated manuṣyalup vārttika is included. | Ordered dependency path from the affix referent, semantic type of each link, human reference and controller analysis. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.52.htm
theorem exactAttribute : RuleExact "1.2.52" transferAttribute attributeSpec := by
  constructor
  · intro q
    simp [transferAttribute,attributeSpec,carry_iff,pair_iff,List.isEmpty_iff,and_assoc]
  · exact ⟨⟨pancala,[.quality],⟨.masc,.pl⟩⟩,by decide⟩
  · exact ⟨⟨pancala,[.classNoun,.quality],⟨.masc,.pl⟩⟩,by decide⟩

/-! ## Joint mention

An occurrence is a whole analysed word. Its slot is the common
prospective case and number in joint expression as in the first
interpretation of 1.2.64. The actual inflection is later. The kin
keys select the cited words, excluding alternative names for those
relationships. Multiple occurrences on either side are allowed.

A survivor list records the retained lexical occurrence and the
effective number for subsequent inflection. All referents of the
input remain intended. Leaving the list intact authorizes the
unreduced coordination. Its internal word order, including priorities
of respect, is fixed separately when making the dvandva.
-/

open Batch.B063 (Case)
open Retention (Intent)

inductive Kin where
  | brother | sister | son | daughter | father | mother | fatherInLaw | motherInLaw | other
  deriving DecidableEq

/-- The basis identifies the lexical material before the relevant
contrasts. Features in the trace describe the actual derivation in
order, including any further distinctions of form or sense. E.g.
Indrāṇī involves a wife relation in addition to feminine gender.
An uninflected indeclinable can have no assigned gender. -/
inductive Factor where
  | gender (g : Gender)
  | lineage (gotra : Bool)
  | form (piece : String)
  | sense (key : Nat)
  deriving DecidableEq

structure Animal where
  domesticated : Bool
  young : Bool
  hoofDivisions : Nat
  individuals : Nat
  deriving DecidableEq

structure Item where
  index : Nat
  stem : String
  slot : Case × Count
  gender : Option Gender
  kin : Kin := .other
  basis : String
  trace : List Factor := []
  animal : Option Animal := none
  deriving DecidableEq

structure Joint where
  intent : Intent
  first : Item
  second : Item
  further : List Item
  result : List Item × Count

def Joint.members (q : Joint) := q.first :: q.second :: q.further

def together (q : Joint) :=
  q.intent == .joint && q.members.all fun x => x.slot == q.first.slot

def Together (q : Joint) :=
  q.intent = .joint ∧ ∀ x ∈ q.members, ∀ y ∈ q.members, x.slot = y.slot

private theorem together_iff (q : Joint) : together q = true ↔ Together q := by
  simp only [together,Together,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
  apply and_congr_right'
  exact ⟨fun h x hx y hy => (h x hx).trans (h y hy).symm,
         fun h x hx => h x hx q.first (by simp [Joint.members])⟩

def select (q : Joint) (test : Item → Bool) (one keep : Bool) :=
  let normal := q.first.slot.2
  let numbers := if one then [Count.sg, normal] else [normal]
  let choices := (q.members.filter test).flatMap fun x => numbers.map fun n => ([x],n)
  (if keep then (q.members, normal) :: choices else choices).contains q.result

def Survives (q : Joint) (p : Item → Prop) (n : Count) :=
  ∃ x ∈ q.members, p x ∧ q.result = ([x],n)

def Intact (q : Joint) := q.result = (q.members, q.first.slot.2)

private theorem select_iff (q : Joint) (b : Item → Bool) (p : Item → Prop)
    (h : ∀ x, b x = true ↔ p x) (one keep : Bool) :
    select q b one keep = true ↔ (keep = true ∧ Intact q) ∨
      (one = true ∧ Survives q p .sg) ∨ Survives q p q.first.slot.2 := by
  cases keep <;> cases one <;>
    simp only [select,List.contains_iff_mem,Bool.false_eq_true,↓reduceIte,
      List.mem_cons,List.mem_flatMap,List.map_cons,List.map_nil,List.mem_filter,List.not_mem_nil,
      or_false,false_and,true_and,false_or,Intact, and_or_left, exists_or,Survives,h,and_assoc]

def pair (q : Joint) (a b : Kin) :=
  q.members.any (fun x => x.kin == a) && q.members.any (fun x => x.kin == b) &&
    q.members.all fun x => [a,b].contains x.kin

def Pair (q : Joint) (a b : Kin) :=
  (∃ x ∈ q.members, x.kin = a) ∧ (∃ x ∈ q.members, x.kin = b) ∧
    ∀ x ∈ q.members, x.kin = a ∨ x.kin = b

private theorem pair_kin (q : Joint) (a b : Kin) : pair q a b = true ↔ Pair q a b := by
  simp [pair,Pair,and_assoc]

def kinChoice (a b : Kin) (optional : Bool) (q : Joint) :=
  together q && pair q a b && select q (fun x => x.kin == a) false optional

def KinChoice (a b : Kin) (q : Joint) :=
  Together q ∧ Pair q a b ∧
    Survives q (fun x => x.kin = a) q.first.slot.2

def KinOption (a b : Kin) (q : Joint) :=
  Together q ∧ Pair q a b ∧
    (Intact q ∨ Survives q (fun x => x.kin = a) q.first.slot.2)

private theorem kin_iff (a b : Kin) (opt : Bool) (q : Joint) :
    kinChoice a b opt q = true ↔
      if opt then KinOption a b q else KinChoice a b q := by
  have eq := select_iff q (fun x => x.kin == a) (fun x => x.kin = a) (fun _ => by simp)
  cases opt <;>
    simp [kinChoice,together_iff,pair_kin,eq,KinOption,KinChoice,and_assoc]

def siblings (q : Joint) :=
  kinChoice .brother .sister false q || kinChoice .son .daughter false q

def siblingsSpec (q : Joint) :=
  KinChoice .brother .sister q ∨ KinChoice .son .daughter q

private def term (n : Nat) (s : String) (g : Gender) (k : Kin) : Item :=
  {index := n, stem := s, slot := (.nom,.du), gender := some g, kin := k, basis := s}

-- coverage: 1.2.68 | exactSiblings | Bhrātṛ survives with svasṛ and putra with duhitṛ in joint expression, in the corresponding pairs only.
-- reading: 1.2.68 | exactSiblings | Kāśikā's yathāsaṅkhya, taking these named pairs even with differing stems. Neither pair has an optional unreduced branch. | Lexical occurrences, intention to express jointly, effective slots and proposed survivor with number. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.68.htm
theorem exactSiblings : RuleExact "1.2.68" siblings siblingsSpec := by
  let x := term 1 "bhrātṛ" .masc .brother
  let y := term 2 "svasṛ" .fem .sister
  constructor
  · intro q
    simp [siblings,kin_iff,siblingsSpec]
  · exact ⟨⟨.joint,y,x,[],([x],.du)⟩, by decide +revert⟩
  · exact ⟨⟨.joint,y,x,[],([y,x],.du)⟩, by decide +revert⟩

-- coverage: 1.2.70 | exactParents | Retain pitṛ with mātṛ or leave both for coordination, preserving the intended number.
-- reading: 1.2.70 | exactParents | Kāśikā carries anyatarasyām into retention itself and discontinues optional singular treatment. | Lexical occurrences, joint-expression context, common case and number, proposed list and number. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.70.htm
theorem exactParents : RuleExact "1.2.70" (kinChoice .father .mother true)
    (KinOption .father .mother) := by
  let x := term 1 "pitṛ" .masc .father
  let y := term 2 "mātṛ" .fem .mother
  constructor
  · intro q
    simp [kin_iff]
  · exact ⟨⟨.joint,y,x,[],([y,x],.du)⟩, by decide +revert⟩
  · exact ⟨⟨.joint,y,x,[],([x],.sg)⟩, by decide +revert⟩

-- coverage: 1.2.71 | exactInLaws | Retain śvaśura with śvaśrū or preserve the full list without introducing a singular option.
-- reading: 1.2.71 | exactInLaws | Kāśikā continues optional retention for these two words under joint mention. | Lexical identities, intention, prospective inflectional slots and proposed output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.71.htm
theorem exactInLaws : RuleExact "1.2.71" (kinChoice .fatherInLaw .motherInLaw true)
    (KinOption .fatherInLaw .motherInLaw) := by
  let x := term 1 "śvaśura" .masc .fatherInLaw
  let y := term 2 "śvaśrū" .fem .motherInLaw
  constructor
  · intro q
    simp [kin_iff]
  · exact ⟨⟨.joint,y,x,[],([x],.du)⟩, by decide +revert⟩
  · exact ⟨⟨.joint,y,x,[],([y],.du)⟩, by decide +revert⟩

/-! ### The gender-only contrast

A trace lists features of the grammatical formation before inflection.
When gender alone determines a variant its details are represented by
a gender factor, even if the same spelling is used for both genders.
A difference of lexical basis, a non-gender formative or a further
distinguishing sense remains after removing those factors. Referent
identity itself is immaterial. The rule is applied to the entire group.
-/

def notGender : Factor → Bool
  | .gender _ => false
  | _ => true

def signature (x : Item) := (x.basis, x.trace.filter notGender)

def alike (q : Joint) := q.members.all fun x => signature x == signature q.first

def Alike (q : Joint) :=
  ∀ x ∈ q.members, ∀ y ∈ q.members,
    x.basis = y.basis ∧ x.trace.filter notGender = y.trace.filter notGender

private theorem alike_iff (q : Joint) : alike q = true ↔ Alike q := by
  simp only [alike,Alike,List.all_eq_true,beq_iff_eq]
  constructor
  · intro h x hx y hy
    exact Prod.mk.inj ((h x hx).trans (h y hy).symm)
  · intro h x hx
    exact Prod.ext (h x hx _ (by simp [Joint.members])).1
      (h x hx _ (by simp [Joint.members])).2

def hasGender (g : Gender) (x : Item) := x.gender == some g

def mixed (q : Joint) (g : Gender) (others : List Gender) :=
  together q && alike q && q.members.any (hasGender g) &&
    (q.members.any fun x => x.gender.any others.contains) &&
    q.members.all fun x => x.gender.any (g :: others).contains

def Mixed (q : Joint) (g : Gender) (others : List Gender) :=
  Together q ∧ Alike q ∧ (∃ x ∈ q.members, x.gender = some g) ∧
    (∃ x ∈ q.members, ∃ z ∈ others, x.gender = some z) ∧
    ∀ x ∈ q.members, ∃ z ∈ g :: others, x.gender = some z

private theorem isGender (z : Option Gender) (gs : List Gender) :
    z.any gs.contains = true ↔ ∃ g ∈ gs, z = some g := by
  cases z <;> simp

private theorem mixed_iff (q : Joint) (g : Gender) (gs : List Gender) :
    mixed q g gs = true ↔ Mixed q g gs := by
  simp only [mixed,Mixed,hasGender,Bool.and_eq_true,together_iff,alike_iff,
    List.any_eq_true,List.all_eq_true,beq_iff_eq,isGender,and_assoc]

def retains (q : Joint) (g : Gender) (one : Bool) := select q (hasGender g) one false

def Remains (q : Joint) (g : Gender) (n : Count) :=
  Survives q (fun x => x.gender = some g) n

private theorem retains_iff (q : Joint) (g : Gender) (one : Bool) :
    retains q g one = true ↔ (one = true ∧ Remains q g .sg) ∨ Remains q g q.first.slot.2 := by
  rw [retains,select_iff _ _ (fun x => x.gender = some g) (fun _ => by simp [hasGender])]
  simp [Remains]

def masculine (q : Joint) := mixed q .masc [.fem] && retains q .masc false

def masculineSpec (q : Joint) := Mixed q .masc [.fem] ∧ Remains q .masc q.first.slot.2

private def swan (n : Nat) (g : Gender) : Item :=
  {index := n, stem := if g = .masc then "haṃsa" else "haṃsī", basis := "haṃsa",
   slot := (.nom,.du), gender := some g, trace := [.gender g]}

-- coverage: 1.2.67 | exactMasculine | Select a masculine occurrence from words differing in masculine and feminine gender alone.
-- reading: 1.2.67 | exactMasculine | Nyāsa's divided reading includes identical spellings of the two genders. This precedes the special herd rule. | Joint slots, lexical bases, genders, derivational features and other distinguishing meanings. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.67.htm
theorem exactMasculine : RuleExact "1.2.67" masculine masculineSpec := by
  let x := swan 1 .masc
  let y := swan 2 .fem
  constructor
  · intro q
    simp [masculine,mixed_iff,retains_iff,masculineSpec]
  · exact ⟨⟨.joint,x,y,[],([x],.du)⟩, by decide +revert⟩
  · exact ⟨⟨.joint,x,y,[],([y],.du)⟩, by decide +revert⟩

/-- Bālamanoramā on 1.2.69 takes ekavat as evidence against applying
the reduction to samāhāra. Ordinary number in itaretarayoga is dual or
plural. Only the added ekavat treatment can yield a singular here. -/
inductive Coordination where
  | itaretara | samahara
  deriving DecidableEq

structure NeuterReading where
  kind : Coordination
  group : Joint

/-- The same passage also excludes singular odanam for the pair
odanaḥ and odanam even on the itaretara reading. We implement the
cited anabhidhāna of this mixed lexical pair in either order. The
stem key denotes the lexical entry. This local restriction makes no
general prediction about the usage of other homonymous nouns. -/
def ricePair (q : Joint) : Bool :=
  let keys := q.members.map fun x => (x.stem, x.gender)
  let m := ("odana", some Gender.masc)
  let n := ("odana", some Gender.neuter)
  keys == [m,n] || keys == [n,m]

def Odana (q : Joint) : Prop :=
  q.further = [] ∧ q.first.stem = "odana" ∧ q.second.stem = "odana" ∧
    ((q.first.gender = some .masc ∧ q.second.gender = some .neuter) ∨
     (q.first.gender = some .neuter ∧ q.second.gender = some .masc))

private theorem ricePair_iff (q : Joint) : ricePair q = true ↔ Odana q := by
  simp [ricePair, Joint.members, Odana, and_or_left, and_assoc, and_left_comm, and_comm]

def neuter (r : NeuterReading) :=
  let q := r.group
  r.kind == .itaretara && q.first.slot.2 != .sg &&
    mixed q .neuter [.masc,.fem] && retains q .neuter (!ricePair q)

def mixedNeuterSpec (r : NeuterReading) :=
  let q := r.group
  r.kind = .itaretara ∧ (q.first.slot.2 = .du ∨ q.first.slot.2 = .pl) ∧
    Mixed q .neuter [.masc,.fem] ∧
    ((¬ Odana q ∧ Remains q .neuter .sg) ∨ Remains q .neuter q.first.slot.2)

private def white (n : Nat) (g : Gender) : Item :=
  {index := n, stem := if g = .fem then "śuklā" else "śukla", slot := (.nom,.pl),
   gender := some g, basis := "śukla", trace := [.gender g]}

-- coverage: 1.2.69 | exactMixedNeuter | Retain a neuter term in mixed-gender itaretara coordination, with optional singular except for the odana pair.
-- reading: 1.2.69 | exactMixedNeuter | Bālamanoramā excludes samāhāra, makes reduction obligatory and blocks the exceptional singular for masculine and neuter odana. Nyāsa excludes further semantic differences. | Coordination type, ordinary case-number slots, lexical stems, genders, bases and remaining formal and semantic features. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.69.htm
theorem exactMixedNeuter : RuleExact "1.2.69" neuter mixedNeuterSpec := by
  let x := white 1 .masc
  let y := white 2 .fem
  let z := white 3 .neuter
  constructor
  · intro r
    have ordinary (n : Count) : n ≠ .sg ↔ n = .du ∨ n = .pl := by cases n <;> decide
    have literal (q : Joint) : (!ricePair q) = true ↔ ¬ Odana q := by
      rw [← ricePair_iff]
      cases ricePair q <;> decide
    simp only [neuter,mixedNeuterSpec,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
      ordinary,mixed_iff,retains_iff,literal,and_assoc]
  · exact ⟨⟨.itaretara,⟨.joint,x,y,[z],([z],.sg)⟩⟩, by decide +revert⟩
  · exact ⟨⟨.samahara,⟨.joint,x,y,[z],([z],.sg)⟩⟩, by decide +revert⟩

private def rice (n : Nat) (g : Gender) : Item :=
  {index := n, stem := "odana", slot := (.nom,.du), gender := some g,
   basis := "odana", trace := [.gender g]}

theorem odanaContrast :
    let m := rice 1 .masc
    let n := rice 2 .neuter
    neuter ⟨.itaretara,⟨.joint,m,n,[],([n],.sg)⟩⟩ = false ∧
    neuter ⟨.itaretara,⟨.joint,n,m,[],([n],.sg)⟩⟩ = false ∧
    neuter ⟨.itaretara,⟨.joint,m,n,[],([n],.du)⟩⟩ = true ∧
    neuter ⟨.samahara,⟨.joint,m,n,[],([n],.sg)⟩⟩ = false ∧
    neuter ⟨.samahara,⟨.joint,m,n,[],([n],.du)⟩⟩ = false := by decide

def herdAnimal (x : Item) :=
  x.animal.any fun b => b.domesticated && !b.young && 1 < b.hoofDivisions

def size (q : Joint) :=
  (q.members.map fun x => ((x.animal.map Animal.individuals).getD 0)).sum

def herd (q : Joint) :=
  mixed q .masc [.fem] && q.first.slot.2 == .pl && 2 < size q &&
    q.members.all herdAnimal

def Herd (q : Joint) :=
  Mixed q .masc [.fem] ∧ q.first.slot.2 = .pl ∧ 3 ≤ size q ∧
  ∀ x ∈ q.members, ∃ b, x.animal = some b ∧ b.domesticated = true ∧
    b.young = false ∧ 2 ≤ b.hoofDivisions

def domestic (q : Joint) := herd q && retains q .fem false

def domesticSpec (q : Joint) := Herd q ∧ Remains q .fem q.first.slot.2

private theorem herd_iff (q : Joint) : herd q = true ↔ Herd q := by
  have fact (x : Item) : herdAnimal x = true ↔
      ∃ b, x.animal = some b ∧ b.domesticated = true ∧ b.young = false ∧
        2 ≤ b.hoofDivisions := by
    cases e : x.animal <;> simp [herdAnimal,e,and_assoc]
    omega
  simp only [herd,Herd,Bool.and_eq_true,mixed_iff,beq_iff_eq,List.all_eq_true,fact,and_assoc,
    decide_eq_true_eq]
  <;> rfl

private def cow (n : Nat) (g : Gender) : Item :=
  {index := n, stem := "go", slot := (.nom,.pl), gender := some g, basis := "go",
   trace := [.gender g], animal := some ⟨true,false,2,1⟩}

-- coverage: 1.2.73 | exactDomestic | For mixed-gender groups of mature domestic animals with divided hooves, retain a feminine member.
-- reading: 1.2.73 | exactDomestic | Nyāsa contrasts a herd of more than two with a pair, applies age to the animals and includes the specified divided-hoof restriction. | Joint expression, ordinary number, disjoint counts, gender variants and individual species and age facts. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.73.htm
theorem exactDomestic : RuleExact "1.2.73" domestic domesticSpec := by
  let x := cow 1 .masc
  let y := cow 2 .fem
  let z := cow 3 .masc
  constructor
  · intro q
    simp [domestic,herd_iff,retains_iff,domesticSpec]
  · exact ⟨⟨.joint,x,y,[z],([y],.pl)⟩,by decide +revert⟩
  · exact ⟨⟨.joint,x,y,[z],([x],.pl)⟩,by decide +revert⟩

def resolveGender (q : Joint) := if herd q then domestic q else masculine q

theorem ageContrast :
    let x := cow 1 .masc
    let y := cow 2 .fem
    let z := cow 3 .masc
    let calf := {z with animal := some ⟨true,true,2,1⟩}
    resolveGender ⟨.joint,x,y,[z],([y],.pl)⟩ = true ∧
    resolveGender ⟨.joint,x,y,[calf],([y],.pl)⟩ = false ∧
    resolveGender ⟨.joint,x,y,[calf],([x],.pl)⟩ = true := by decide

theorem herdPriority (q : Joint) (h : Herd q) :
    resolveGender q = true ↔ Remains q .fem q.first.slot.2 := by
  simp [resolveGender,(herd_iff q).mpr h,exactDomestic.iff_spec,domesticSpec,h]

/-! ### Gotra and yuvan

The lineage factor records the effective designation, gotra (true)
or yuvan (false), for a particular patronymic formation. In a chain
the outermost such factor determines the designation. A bare founder
has none. Compare the technical reading in Nyāsa and
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.163.htm .
A form or meaning arising solely from the generations is represented
by those factors. Other distinctions, e.g. Sauvīra origin or contempt,
have their own entries. Comparing family spellings alone would lose
the counterexample Bhāgavitti and Bhāgavittika.

The ordinary comparison keeps gender fixed. In 66 the expressly
permitted further distinction is the feminine character of the
retained gotra term. Masculine treatment concerns its semantic gender
for subsequent operations. The output still identifies the actual
occurrence, including its prior feminine history.
-/

def grade (x : Item) := x.trace.reverse.findSome? fun f =>
  match f with
  | .lineage old => some old
  | _ => none

def commonMark : Factor → Bool
  | .lineage _ | .gender _ => false
  | _ => true

def familyKey (x : Item) := (x.basis,x.trace.filter commonMark)

def family (q : Joint) :=
  together q && (q.members.all fun x => (grade x).isSome && familyKey x == familyKey q.first) &&
    q.members.any fun x => grade x == some false

def Family (q : Joint) :=
  Together q ∧ (∀ x ∈ q.members, ∃ old, grade x = some old) ∧
    (∀ x ∈ q.members, ∀ y ∈ q.members, x.basis = y.basis ∧
      x.trace.filter commonMark = y.trace.filter commonMark) ∧
    ∃ x ∈ q.members, grade x = some false

private theorem family_iff (q : Joint) : family q = true ↔ Family q := by
  simp only [family, Family, Bool.and_eq_true, together_iff, List.all_eq_true,
    List.any_eq_true, beq_iff_eq, Option.isSome_iff_exists, and_assoc]
  apply and_congr_right'
  constructor
  · rintro ⟨h,j⟩
    exact ⟨fun x hx => (h x hx).1, fun x hx y hy =>
      Prod.mk.inj ((h x hx).2.trans (h y hy).2.symm),j⟩
  · rintro ⟨h,m,j⟩
    refine ⟨?_,j⟩
    intro x hx
    obtain ⟨a,b⟩ := m x hx q.first (by simp [Joint.members])
    exact ⟨h x hx,Prod.ext a b⟩

def generations (q : Joint) :=
  family q && (q.members.all fun x => x.gender == q.first.gender) &&
    select q (fun x => grade x == some true) false false

def generationSpec (q : Joint) :=
  Family q ∧ (∀ x ∈ q.members, ∀ y ∈ q.members, x.gender = y.gender) ∧
    Survives q (fun x => grade x = some true) q.first.slot.2

private def ancestor (n : Nat) (s : String) (old : Bool) (g : Gender) : Item :=
  {index := n, stem := s, basis := "garga", slot := (.nom,.du), gender := some g,
   trace := [.lineage old, .gender g]}

private def senior := ancestor 1 "gārgya" true .masc
private def junior := ancestor 2 "gārgyāyaṇa" false .masc
private def gargi := ancestor 3 "gārgī" true .fem

-- coverage: 1.2.65 | exactGeneration | Retain a gotra occurrence with yuvan when only the lineage formation distinguishes the words.
-- reading: 1.2.65 | exactGeneration | Kāśikā and Nyāsa take vṛddha as the older technical term for gotra. Other differences are excluded before the special feminine prescription. | Joint slots, family basis, grammatical gender, derivational history with lineage designations and independent distinctions. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.65.htm
theorem exactGeneration : RuleExact "1.2.65" generations generationSpec := by
  constructor
  · intro q
    have h := select_iff q (fun x => grade x == some true)
      (fun x => grade x = some true) (fun _ => by simp)
    simp only [generations,generationSpec,Bool.and_eq_true,family_iff,List.all_eq_true,
      beq_iff_eq,h,Bool.false_eq_true,false_and,false_or,and_assoc]
    apply and_congr_right'
    apply and_congr_left'
    exact ⟨fun e x hx y hy => (e x hx).trans (e y hy).symm,
      fun e x hx => e x hx q.first (by simp [Joint.members])⟩
  · exact ⟨⟨.joint,senior,junior,[],([senior],.du)⟩,by decide⟩
  · let extra := {junior with trace := junior.trace ++ [Factor.sense 42]}
    exact ⟨⟨.joint,senior,extra,[],([senior],.du)⟩,by decide +revert⟩

/-- The effective grammatical gender is a separate part of the output.
The case-number slot and the selected occurrence belong to the same
retention query. -/
structure Treatment where
  group : Joint
  effectiveGender : Gender

def treat (t : Treatment) :=
  let q := t.group
  family q && select q (fun x => grade x == some true && hasGender .fem x) false false &&
    t.effectiveGender == .masc

def treatSpec (t : Treatment) :=
  Family t.group ∧
    Survives t.group (fun x => grade x = some true ∧ x.gender = some .fem)
      t.group.first.slot.2 ∧ t.effectiveGender = .masc

-- coverage: 1.2.66 | exactTreatment | A feminine gotra term survives joint expression with yuvan and receives masculine treatment.
-- reading: 1.2.66 | exactTreatment | Kāśikā and Nyāsa take puṃvat semantically. Feminine gender of the senior is allowed alongside the lineage distinction, with the remaining grounds of difference excluded. | Joint slot analysis, family and grade histories, gender, additional factors, proposed survivor and its effective gender. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.66.htm
theorem exactTreatment : RuleExact "1.2.66" treat treatSpec := by
  constructor
  · intro t
    have h := select_iff t.group (fun x => grade x == some true && hasGender .fem x)
      (fun x => grade x = some true ∧ x.gender = some .fem) (fun _ => by simp [hasGender])
    simp [treat,treatSpec,family_iff,h,and_assoc]
  · exact ⟨⟨⟨.joint,gargi,junior,[],([gargi],.du)⟩,.masc⟩,by decide⟩
  · exact ⟨⟨⟨.joint,gargi,junior,[],([gargi],.du)⟩,.fem⟩,by decide⟩

theorem differentFamily :
    let other := {junior with basis := "vatsa", stem := "vātsyāyana"}
    treat ⟨⟨.joint,gargi,other,[],([gargi],.du)⟩,.masc⟩ = false := by decide

end Panini.Certified.WordIdentity
