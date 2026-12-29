import Panini.RuleExact
import Panini.Table
import Panini.Batch.B063

/-!
# Local atideśa, number and ekaśeṣa

The numbering in this file follows the pinned sūtrapāṭha.
The principal reading is the Kāśikāvṛtti, checked by wording at
https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः .

## The affix immediately following a root

Atideśa gives a suffix the grammatical behaviour of a marked suffix.
It does not insert another pronounced consonant. The output records the
specific directive on the one focused affix, before resolving competition
or applying a later operation such as guṇa, nasal loss or saṃprasāraṇa.
Taking an optional rule's unchanged path leaves independent causes
intact. A prohibition of kit is a distinct operation.

The left constituents are in grammatical order. A none is a non-root,
including an intervening suffix. Entry is resolved lexical identity,
not surface spelling. The kuṭādi gaṇa is supplied in the traditional
sense from kuṭ kauṭilye through kuṅ śabde. The supplemental proposal
for vyac outside asi is separate. The gāṅ replacement of iṅ has its
own tag. The homonymous motion root is outside that tag.

The spelling records each phoneme by its Śivasūtra representative
including savarṇa vowel lengths. Each aspirate is one segment.
Phonemic and lexical features describe the same upstream analysis.
The initial augment is distinguished even when a natural i would
sound identical. The affix kind tracks the actual pratyaya, including
lakāra identity on its replacements. The class list accommodates
overlap in Vedic classification. Middle means the middle ending of
liṅ itself or the middle ending following sic, as appropriate.
-/

namespace Panini.Certified.Retention

open Batch.B063 (Pada)

inductive Entry where
  | gaForIng | kutadi | oviji | urnun
  | indh | bhu
  | mrdRetroflex | mrdDental | gudh | kus | klis | vad | vasDwell
  | rud | vidKnow | mus | grah | svap | pracch
  | gam | han | yam | stha | ghu
  | sing | svid | mid | ksvid | dhrs
  | other
  deriving DecidableEq, Repr

inductive Meaning where
  | disclosure | marriage | other
  deriving DecidableEq, Repr

structure Root where
  entry : Entry
  first : Sound
  rest : List Sound
  sense : Meaning := .other
  deriving DecidableEq, Repr

def Root.tokens (r : Root) := r.first :: r.rest

inductive Suffix where
  | lit | ling | ktva | san | sic | kta | ktavatu | other
  deriving DecidableEq, Repr

inductive Initial where
  | itAugment | ordinary (x : Sound) | absent
  deriving DecidableEq, Repr

inductive Directive where
  | asNg | asK | suppressK | unchanged
  | asKWithFinalShortI (newRoot : List Sound)
  deriving DecidableEq, Repr

structure Request where
  left : List (Option Root)
  suffix : Suffix
  front : Initial
  result : Directive
  markers : List Sound := []
  classes : List Batch.B063.Class := []
  pada : Option Pada := none

def grant (q : Request) (condition : Bool) (alternatives : List Directive) :=
  (if condition then alternatives else []).contains q.result

def afterRoot (q : Request) (p : Root → Bool) : Bool :=
  q.left.getLast?.join.any p

def After (q : Request) (p : Root → Prop) : Prop :=
  ∃ before r, q.left = before ++ [some r] ∧ p r

private theorem grant_iff (q : Request) (b : Bool) (acts : List Directive) :
    grant q b acts = true ↔ b = true ∧ q.result ∈ acts := by
  cases b <;> simp [grant]

private theorem after_iff (q : Request) (p : Root → Bool) (P : Root → Prop)
    (h : ∀ r, p r = true ↔ P r) :
    afterRoot q p = true ↔ After q P := by
  have any (x : Option Root) : x.any p = true ↔ ∃ r, x = some r ∧ P r := by
    cases x <;> simp [Option.any, h, eq_comm]
  simp only [afterRoot, any, After]
  constructor
  · rintro ⟨r, hr, hp⟩
    have endAt : q.left.getLast? = some (some r) := by
      cases he : q.left.getLast? with
      | none => simp [he] at hr
      | some v => simpa [he] using congrArg some hr
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp endAt
    exact ⟨l, r, hl, hp⟩
  · rintro ⟨l, r, hq, hp⟩
    exact ⟨r, by simp [hq], hp⟩

def listed (q : Request) (xs : List Entry) : Bool :=
  afterRoot q fun r => xs.contains r.entry

private theorem listed_iff (q : Request) (xs : List Entry) :
    listed q xs = true ↔ After q (fun r => r.entry ∈ xs) :=
  after_iff _ _ _ (by intro r; simp)

def fromGroup (q : Request) :=
  grant q (listed q [.gaForIng, .kutadi] && !q.markers.any
    (fun marker => marker == .«ñ» || marker == .«ṇ»)) [.asNg]

def groupSpec (q : Request) : Prop :=
  After q (fun r => r.entry = .gaForIng ∨ r.entry = .kutadi) ∧
  Sound.«ñ» ∉ q.markers ∧ Sound.«ṇ» ∉ q.markers ∧ q.result = .asNg

-- coverage: 1.2.1 | exactGroup | The iṅ replacement gāṅ and every kuṭādi immediately preceding a suffix confer ṅit behaviour unless ñ or ṇ is an indicator.
-- reading: 1.2.1 | exactGroup | Kāśikā on gāṅ as a substitute and kuṭādi through kuṅ, excluding the separate vyac proposal | Resolved origin and gaṇa membership of roots, constituent sequence and original indicators | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.1.htm
theorem exactGroup : RuleExact "1.2.1" fromGroup groupSpec := by
  refine ⟨?_, ⟨⟨[some ⟨.kutadi,.k,[.u,.«ṭ»],.other⟩], .other, .itAugment, .asNg, [], [], none⟩, by decide⟩,
    ⟨⟨[some ⟨.gaForIng,.g,[.a],.other⟩], .other, .ordinary .s, .asNg, [.p,.«ñ»], [], none⟩, by decide⟩⟩
  intro q
  simp [fromGroup, grant_iff, listed_iff, groupSpec, After, and_assoc,
    Bool.not_eq_true', List.any_eq_false]
  intros
  constructor
  · rintro ⟨hk, ho⟩
    exact ⟨fun h => (hk _ h).1 rfl, fun h => (hk _ h).2 rfl, ho⟩
  · rintro ⟨hn, hm, ho⟩
    exact ⟨fun _ hx => ⟨fun e => hn (e ▸ hx), fun e => hm (e ▸ hx)⟩, ho⟩

def augment (name : Entry) (optional : Bool) (q : Request) :=
  grant q (listed q [name] && q.front == .itAugment)
    (if optional then [.asNg,.unchanged] else [.asNg])

def vijSpec (q : Request) : Prop :=
  After q (fun r => r.entry = .oviji) ∧ q.front = .itAugment ∧ q.result = .asNg

-- coverage: 1.2.2 | exactVij | Ṅit behaviour after o-vijī requires the iṭ augment at the start of the following affix.
-- reading: 1.2.2 | exactVij | Kāśikā on o-vijī bhayacalanayoḥ and iḍādi without the preceding marker exclusions | Lexical identity, ordered left context, origin of affix onset and proposed directive | https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
theorem exactVij : RuleExact "1.2.2" (augment .oviji false) vijSpec := by
  let r : Root := ⟨.oviji,.v,[.i,.j],.other⟩
  refine ⟨?_, ⟨⟨[some r], .other, .itAugment, .asNg, [], [], none⟩, by decide +revert⟩,
    ⟨⟨[some r], .other, .ordinary .i, .asNg, [], [], none⟩, by decide +revert⟩⟩
  intro q
  simp [augment, grant_iff, listed_iff, vijSpec, After, and_assoc]

def urnuSpec (q : Request) : Prop :=
  After q (fun r => r.entry = .urnun) ∧ q.front = .itAugment ∧
  (q.result = .asNg ∨ q.result = .unchanged)

-- coverage: 1.2.3 | exactUrnu | The iṭ-initial affix after ūrṇuñ permits either ṅit behaviour or no change by this rule.
-- reading: 1.2.3 | exactUrnu | Kāśikā on ūrṇuñ ācchādane retaining the iṭ requirement with free optionality | Root identity, ordered constituents, origin of the affix onset and proposed local directive | https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
theorem exactUrnu : RuleExact "1.2.3" (augment .urnun true) urnuSpec := by
  let r : Root := ⟨.urnun,.u,[.r,.«ṇ»,.u],.other⟩
  refine ⟨?_, ⟨⟨[some r], .other, .itAugment, .unchanged, [], [], none⟩, by decide +revert⟩,
    ⟨⟨[some r,none], .other, .itAugment, .asNg, [], [], none⟩, by decide +revert⟩⟩
  intro q
  simp [augment, grant_iff, listed_iff, urnuSpec, After, and_assoc]

def fromClass (q : Request) :=
  grant q (q.classes.contains .sarvadhatuka && !q.markers.contains .p) [.asNg]

def classSpec (q : Request) : Prop :=
  Batch.B063.Class.sarvadhatuka ∈ q.classes ∧
    (∀ marker ∈ q.markers, marker ≠ .p) ∧ q.result = .asNg

-- coverage: 1.2.4 | exactClass | Every sārvadhātuka affix without p as an indicator receives ṅit behaviour independently of its left context.
-- reading: 1.2.4 | exactClass | Kāśikā on the affix class and apit, no inherited iṭ condition | All assigned classes and all original it markers of this affix | https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
theorem exactClass : RuleExact "1.2.4" fromClass classSpec := by
  refine ⟨?_, ⟨⟨[], .other, .ordinary .t, .asNg, [], [.sarvadhatuka], none⟩, by decide⟩,
    ⟨⟨[], .other, .ordinary .t, .asNg, [.p], [.sarvadhatuka], none⟩, by decide⟩⟩
  intro q
  have h : (∀ marker ∈ q.markers, marker ≠ .p) ↔ Sound.p ∉ q.markers :=
    ⟨fun h hp => h _ hp rfl, fun hp _ hm e => hp (e ▸ hm)⟩
  simp [fromClass, classSpec, grant_iff, h, and_assoc]

/-! ## The perfect and named roots

The right edge is tested on arbitrary sequences, so an internal
saṃyoga is immaterial. The two additional roots of 1.2.6 are taken
without apit and without the cluster restriction. The extra four
in the proposed iṣṭi are not in this sūtra.

For 1.2.7–8 we follow the Nyāsa's lexical identifications. In order
these are mṛḍ sukhane, mṛd kṣode, gudh roṣe, kuṣ niṣkarṣe, kliśū
vibādhane, vad vyaktāyāṃ vāci, vas nivāse, then rud in shedding tears,
vid jñāne, muṣ steye, grah upādāne, svap śaye, pracch jñīpsāyām.
This fixes the narrower reading of vid where other commentators also
report a reading including its homonyms.
-/

def vowels : List Sound := [.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au]
def consonant (x : Sound) : Prop := x ∉ vowels
def hal (x : Sound) : Bool := (decode .h 14).contains x

private theorem hal_iff (x : Sound) : hal x = true ↔ consonant x := by
  unfold hal consonant vowels
  rw [decode_haL]
  cases x <;> decide

def cluster (xs : List Sound) : Bool :=
  match xs.reverse with
  | x :: pen :: _ => hal x && hal pen
  | _ => false

def FinalCluster (xs : List Sound) : Prop :=
  ∃ pre x last, xs = pre ++ [x,last] ∧ consonant x ∧ consonant last

private theorem cluster_iff (xs : List Sound) : cluster xs = true ↔ FinalCluster xs := by
  constructor
  · unfold cluster
    split
    · next x pen rest h =>
      intro ok
      obtain ⟨hx,hy⟩ := Bool.and_eq_true _ _ |>.mp ok
      exact ⟨rest.reverse, pen, x, by simpa using congrArg List.reverse h,
        (hal_iff _).mp hy, (hal_iff _).mp hx⟩
    · intro h
      contradiction
  · rintro ⟨pre, x, last, rfl, hx, hy⟩
    simp [cluster, hal_iff, hx, hy]

def perfect (q : Request) :=
  grant q (afterRoot q (fun r => !cluster r.tokens) && q.suffix == .lit &&
    !q.markers.contains .p) [.asK]

def perfectSpec (q : Request) : Prop :=
  After q (fun r => ¬ FinalCluster r.tokens) ∧ q.suffix = .lit ∧
    Sound.p ∉ q.markers ∧ q.result = .asK

-- coverage: 1.2.5 | exactPerfect | Non-pit liṭ acquires kit immediately after a root without a final saṃyoga.
-- reading: 1.2.5 | exactPerfect | Kāśikā on apit and the final cluster condition, including vowel-final roots | Full phoneme sequence, ordered constituents, affix identity, it markers and proposed treatment | https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
theorem exactPerfect : RuleExact "1.2.5" perfect perfectSpec := by
  let r : Root := ⟨.other,.bh,[.i,.d],.other⟩
  refine ⟨?_, ⟨⟨[some r],.lit,.ordinary .a,.asK,[],[],none⟩, by decide +revert⟩,
    ⟨⟨[some r],.lit,.ordinary .i,.asK,[.p],[],none⟩, by decide +revert⟩⟩
  intro q
  have h (r : Root) : (!cluster r.tokens) = true ↔ ¬ FinalCluster r.tokens := by
    rw [← cluster_iff]; simp
  simp [perfect, grant_iff, after_iff q _ _ h, perfectSpec, and_assoc]

def fixedKit (roots : List Entry) (affixes : List Suffix) (q : Request) :=
  grant q (listed q roots && affixes.contains q.suffix) [.asK]

def exceptionalSpec (q : Request) : Prop :=
  After q (fun r => r.entry = .indh ∨ r.entry = .bhu) ∧ q.suffix = .lit ∧ q.result = .asK

-- coverage: 1.2.6 | exactIndhBhu | Liṭ after indh or bhū takes kit even with a final cluster or a p indicator.
-- reading: 1.2.6 | exactIndhBhu | Kāśikā on the two sūtra entries, without the four supplemental roots | Actual direct perfect environment, with lexical root identity and no inference of liṭ availability | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.6.htm
theorem exactIndhBhu : RuleExact "1.2.6" (fixedKit [.indh,.bhu] [.lit]) exceptionalSpec := by
  let r : Root := ⟨.bhu,.bh,[.u],.other⟩
  refine ⟨?_, ⟨⟨[some r],.lit,.ordinary .a,.asK,[.p],[],none⟩, by decide +revert⟩,
    ⟨⟨[some r],.ling,.ordinary .s,.asK,[],[],none⟩, by decide +revert⟩⟩
  intro q
  simp [fixedKit, grant_iff, listed_iff, exceptionalSpec, After, and_assoc]

def mrdRoots : List Entry := [.mrdRetroflex,.mrdDental,.gudh,.kus,.klis,.vad,.vasDwell]

def mrdSpec (q : Request) : Prop :=
  After q (fun r => r.entry = .mrdRetroflex ∨ r.entry = .mrdDental ∨
    r.entry = .gudh ∨ r.entry = .kus ∨ r.entry = .klis ∨ r.entry = .vad ∨
    r.entry = .vasDwell) ∧ q.suffix = .ktva ∧ q.result = .asK

-- coverage: 1.2.7 | exactMrd | Ktvā has obligatory kit after each of the seven named roots, including in the presence of iṭ.
-- reading: 1.2.7 | exactMrd | Kāśikā and Nyāsa, specifically gudh roṣe, kliśū vibādhane and vas nivāse, overriding the seṭ default | Lexical root identity and the adjacent suffix with its actual augment history | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.7.htm
theorem exactMrd : RuleExact "1.2.7" (fixedKit mrdRoots [.ktva]) mrdSpec := by
  let r : Root := ⟨.gudh,.g,[.u,.dh],.other⟩
  refine ⟨?_, ⟨⟨[some r],.ktva,.itAugment,.asK,[.k],[],none⟩, by decide +revert⟩,
    ⟨⟨[some r],.san,.itAugment,.asK,[],[],none⟩, by decide +revert⟩⟩
  intro q
  simp [fixedKit, mrdRoots, grant_iff, listed_iff, mrdSpec, After, and_assoc]

def rudRoots : List Entry := [.rud,.vidKnow,.mus,.grah,.svap,.pracch]

def rudSpec (q : Request) : Prop :=
  After q (fun r => r.entry = .rud ∨ r.entry = .vidKnow ∨ r.entry = .mus ∨
      r.entry = .grah ∨ r.entry = .svap ∨ r.entry = .pracch) ∧
    (q.suffix = .san ∨ q.suffix = .ktva) ∧ q.result = .asK

-- coverage: 1.2.8 | exactRud | Both san and ktvā have kit after each of the six specified roots, independently of suffix onset.
-- reading: 1.2.8 | exactRud | Kāśikā with Nyāsa restricting vid to vid jñāne, retaining ktvā through ca | Analysed identity including the lexical homonym and adjacent suffix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.8.htm
theorem exactRud : RuleExact "1.2.8" (fixedKit rudRoots [.san,.ktva]) rudSpec := by
  let r : Root := ⟨.rud,.r,[.u,.d],.other⟩
  refine ⟨?_, ⟨⟨[some r],.san,.itAugment,.asK,[],[],none⟩, by decide +revert⟩,
    ⟨⟨[some r],.kta,.itAugment,.asK,[.k],[],none⟩, by decide +revert⟩⟩
  intro q
  simp [fixedKit, rudRoots, grant_iff, listed_iff, rudSpec, After, and_assoc]

/-! ## Ablaut-sensitive right edges

In 1.2.10 the Kāśikā reads hal collectively, explicitly allowing
a consonant group. The recognizer scans inward to the first vowel
and makes no assumption about the number of preceding vowels.
The descriptive condition below asks for a decomposition ending
in an iK vowel and a nonempty sequence of consonants.
-/

def ik (nucleus : Sound) : Prop := nucleus ∈ [Sound.i, .u, .«ṛ», .«ḷ»]

def startsJhal : Initial → Bool
  | .ordinary x => (decode .jh 14).contains x
  | _ => false

def Jhal (f : Initial) : Prop :=
  ∃ x, f = .ordinary x ∧ x ∈ [Sound.jh,.bh,.gh,.«ḍh»,.dh,.j,.b,.g,.«ḍ»,.d,
    .kh,.ph,.ch,.«ṭh»,.th,.c,.«ṭ»,.t,.k,.p,.«ś»,.«ṣ»,.s,.h]

private theorem jhal_iff (f : Initial) : startsJhal f = true ↔ Jhal f := by
  have table : decode .jh 14 = [Sound.jh,.bh,.gh,.«ḍh»,.dh,.j,.b,.g,.«ḍ»,.d,
      .kh,.ph,.ch,.«ṭh»,.th,.c,.«ṭ»,.t,.k,.p,.«ś»,.«ṣ»,.s,.h] := by decide
  cases f <;> simp [startsJhal, Jhal, table]

def endsWith (p : Sound → Bool) (r : Root) := r.tokens.getLast?.any p

def Ending (p : Sound → Prop) (r : Root) : Prop :=
  ∃ pre nucleus, r.tokens = pre ++ [nucleus] ∧ p nucleus

private theorem ending_iff (p : Sound → Bool) (P : Sound → Prop)
    (hp : ∀ nucleus, p nucleus = true ↔ P nucleus) (r : Root) :
    endsWith p r = true ↔ Ending P r := by
  unfold endsWith Ending
  constructor
  · cases he : r.tokens.getLast? with
    | none => simp [Option.any]
    | some nucleus =>
      obtain ⟨xs, h⟩ := List.getLast?_eq_some_iff.mp he
      exact fun hv => ⟨xs, nucleus, h, (hp nucleus).mp hv⟩
  · rintro ⟨xs, nucleus, h, hv⟩
    simp [h, Option.any, hp, hv]

def openIk := endsWith (fun nucleus => (decode .i 2).contains nucleus)

/-- Internal scan in reverse order. -/
def seekIk : List Sound → Bool
  | [] => false
  | x :: xs => if hal x then seekIk xs else (decode .i 2).contains x

def closedIk (r : Root) : Bool :=
  match r.tokens.reverse with
  | [] => false
  | x :: xs => hal x && seekIk xs

def Closed (r : Root) : Prop :=
  ∃ pre nucleus coda, r.tokens = pre ++ nucleus :: coda ∧ ik nucleus ∧
    coda ≠ [] ∧ ∀ x ∈ coda, consonant x

private theorem ikVowel {nucleus : Sound} (hv : ik nucleus) : ¬ consonant nucleus := by
  simp [ik] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> simp [consonant, vowels]

private theorem seek_ok (xs : List Sound) (h : seekIk xs = true) :
    ∃ pre nucleus cs, xs.reverse = pre ++ nucleus :: cs ∧ ik nucleus ∧ ∀ x ∈ cs, consonant x := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [seekIk] at h
    split at h
    · next hx =>
      obtain ⟨pre,nucleus,cs,eq,hv,hcs⟩ := ih h
      refine ⟨pre,nucleus,cs ++ [x],by simp [eq],hv,?_⟩
      simpa only [List.forall_mem_append, List.forall_mem_singleton] using And.intro hcs ((hal_iff x).mp hx)
    · exact ⟨xs.reverse, x, [], List.reverse_cons, by simpa [decode_iK, ik] using h,
        by simp⟩

private theorem seek_all (cs : List Sound) (nucleus : Sound) (before : List Sound)
    (hc : ∀ x ∈ cs, consonant x) (hv : ik nucleus) :
    seekIk (cs ++ nucleus :: before) = true := by
  induction cs with
  | nil => simpa [seekIk, hal_iff, ikVowel hv, decode_iK, ik] using hv
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hc
    simp [seekIk, hal_iff, hc.1, ih hc.2]

private theorem closed_iff (r : Root) : closedIk r = true ↔ Closed r := by
  constructor
  · unfold closedIk
    split
    · intro h; contradiction
    · next x xs he =>
      intro h
      obtain ⟨hx,hs⟩ := (Bool.and_eq_true _ _).mp h
      obtain ⟨pre,nucleus,cs,eq,hv,hcs⟩ := seek_ok _ hs
      refine ⟨pre,nucleus,cs ++ [x],?_,hv,by simp,?_⟩
      · simpa [eq] using congrArg List.reverse he
      · simpa only [List.forall_mem_append, List.forall_mem_singleton] using And.intro hcs ((hal_iff x).mp hx)
  · rintro ⟨pre,nucleus,cs,eq,hv,hne,hcs⟩
    have csrev : ∀ x ∈ cs.reverse, consonant x := by simpa
    unfold closedIk
    rw [eq, List.reverse_append, List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append]
    cases he : cs.reverse with
    | nil => simp at he; contradiction
    | cons x xs =>
      rw [he, List.forall_mem_cons] at csrev
      simp [hal_iff, csrev.1, seek_all xs nucleus pre.reverse csrev.2 hv]

def sanMark (test : Root → Bool) (q : Request) :=
  grant q (afterRoot q test && q.suffix == .san && startsJhal q.front) [.asK]

def sanSpec (test : Root → Prop) (q : Request) : Prop :=
  After q test ∧ q.suffix = .san ∧ Jhal q.front ∧ q.result = .asK

private theorem san_iff (test : Root → Bool) (P : Root → Prop)
    (h : ∀ r, test r = true ↔ P r) (q : Request) :
    sanMark test q = true ↔ sanSpec P q := by
  simp [sanMark, grant_iff, after_iff q test P h, jhal_iff, sanSpec, and_assoc]

-- coverage: 1.2.9 | exactSanOpen | San takes kit when it begins in jhaL and directly follows a root ending in iK.
-- reading: 1.2.9 | exactSanOpen | Kāśikā drops ktvā and keeps san, including savarṇa lengths of the final iK | Phoneme representatives and actual affix onset after any augment | https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
theorem exactSanOpen : RuleExact "1.2.9" (sanMark openIk) (sanSpec (Ending ik)) := by
  let r : Root := ⟨.other,.c,[.i],.other⟩
  refine ⟨?_, ⟨⟨[some r],.san,.ordinary .s,.asK,[],[],none⟩, by decide +revert⟩,
    ⟨⟨[some r],.san,.itAugment,.asK,[],[],none⟩, by decide +revert⟩⟩
  exact san_iff _ _ (ending_iff _ ik (by intro nucleus; simp [ik, decode_iK]))

-- coverage: 1.2.10 | exactSanClosed | San beginning in jhaL has kit after iK followed by a nonempty root-final consonant group of any length.
-- reading: 1.2.10 | exactSanClosed | Kāśikā on collective hal and adjacency to iK, including clusters | Root tokens and actual onset of the immediately following suffix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.10.htm
theorem exactSanClosed : RuleExact "1.2.10" (sanMark closedIk) (sanSpec Closed) := by
  let r : Root := ⟨.other,.bh,[.i,.d],.other⟩
  refine ⟨san_iff _ _ closed_iff, ⟨⟨[some r],.san,.ordinary .s,.asK,[],[],none⟩, by decide +revert⟩,
    ⟨⟨[some r],.san,.itAugment,.asK,[],[],none⟩, by decide +revert⟩⟩

/-! ## Middle endings

The first three licences require a jhaL onset after augmentation.
For liṅ we use the parsed middle liṅ realization beginning with
sīyuṭ when applicable, as in the Nyāsa on 1.2.11. Affix insertion and
all intervening class signs have already been resolved. For 1.2.12
ṛ-varṇa includes long ṝ. From 1.2.14 only sic remains and the
jhaL condition lapses. A substituted vadh is no longer han here.
-/

def middle (q : Request) : Bool :=
  [Suffix.ling,.sic].contains q.suffix && startsJhal q.front && q.pada == some .atmane

def Middle (q : Request) : Prop :=
  (q.suffix = .ling ∨ q.suffix = .sic) ∧ Jhal q.front ∧ q.pada = some .atmane

private theorem middle_iff (q : Request) : middle q = true ↔ Middle q := by
  simp [middle, Middle, jhal_iff, and_assoc]

def finite (p : Root → Bool) (acts : List Directive) (q : Request) :=
  grant q (afterRoot q p && middle q) acts

def finiteSpec (p : Root → Prop) (q : Request) : Prop :=
  After q p ∧ Middle q ∧ q.result = .asK

-- coverage: 1.2.11 | exactClosedMiddle | Middle liṅ and sic beginning in jhaL acquire kit after a root whose last vowel is iK with a nonempty consonantal coda.
-- reading: 1.2.11 | exactClosedMiddle | Kāśikā and Nyāsa on middle endings and sīyuṭ, with the preceding collective hal condition | Complete root, adjacent affix onset after augmentation and pada of the personal ending | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.11.htm
-- connects: Panini.Table | Panini.Batch.B063 | exactClosedMiddle | The terminal hal scan and the jhaL interval are combined with the pada of the inflection.
theorem exactClosedMiddle : RuleExact "1.2.11" (finite closedIk [.asK]) (finiteSpec Closed) := by
  let r : Root := ⟨.other,.bh,[.i,.d],.other⟩
  refine ⟨?_, ⟨⟨[some r],.ling,.ordinary .s,.asK,[],[],some .atmane⟩, by decide +revert⟩,
    ⟨⟨[some r],.sic,.ordinary .s,.asK,[],[],some .parasmai⟩, by decide +revert⟩⟩
  intro q
  simp [finite, grant_iff, after_iff _ _ _ closed_iff, middle_iff, finiteSpec, and_assoc]

def finalR := endsWith (· == .«ṛ»)

-- coverage: 1.2.12 | exactFinalR | Final vocalic ṛ or ṝ licenses kit for jhaL-initial liṅ and sic with middle endings.
-- reading: 1.2.12 | exactFinalR | Kāśikā and Nyāsa take ṛ-varṇa at the end of any root, removing the consonant coda requirement | Representative of the final phoneme, actual affix onset, affix identity and personal ending | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.12.htm
theorem exactFinalR : RuleExact "1.2.12" (finite finalR [.asK]) (finiteSpec (Ending (· = .«ṛ»))) := by
  let r : Root := ⟨.other,.k,[.«ṛ»],.other⟩
  refine ⟨?_, ⟨⟨[some r],.sic,.ordinary .s,.asK,[],[],some .atmane⟩, by decide +revert⟩,
    ⟨⟨[some r],.sic,.itAugment,.asK,[],[],some .atmane⟩, by decide +revert⟩⟩
  intro q
  have h : ∀ r, finalR r = true ↔ Ending (· = .«ṛ») r :=
    ending_iff _ _ (by intro x; simp)
  simp [finite, grant_iff, after_iff _ _ _ h, middle_iff, finiteSpec, and_assoc]

def gamSpec (q : Request) : Prop :=
  After q (fun r => r.entry = .gam) ∧ Middle q ∧
    (q.result = .asK ∨ q.result = .unchanged)

-- coverage: 1.2.13 | exactGam | For gam in the same middle liṅ or sic environment, kit and the unchanged path are both available.
-- reading: 1.2.13 | exactGam | Kāśikā retains jhaL as well as ātmanepada and adds free choice for gam | Lexical identity, affix identity, actual onset, pada and proposed directive | https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
theorem exactGam : RuleExact "1.2.13" (finite (fun r => r.entry == .gam) [.asK,.unchanged]) gamSpec := by
  let r : Root := ⟨.gam,.g,[.a,.m],.other⟩
  refine ⟨?_, ⟨⟨[some r],.sic,.ordinary .s,.unchanged,[],[],some .atmane⟩, by decide +revert⟩,
    ⟨⟨[some r],.ling,.itAugment,.asK,[],[],some .atmane⟩, by decide +revert⟩⟩
  intro q
  have h (r : Root) : (r.entry == Entry.gam) = true ↔ r.entry = .gam := beq_iff_eq
  simp [finite, grant_iff, after_iff q _ _ h, middle_iff, gamSpec, and_assoc]

def sic (q : Request) : Bool :=
  q.suffix == .sic && q.pada == some .atmane

def Sic (q : Request) : Prop := q.suffix = .sic ∧ q.pada = some .atmane

private theorem sic_iff (q : Request) : sic q = true ↔ Sic q := by simp [sic, Sic]

def han (q : Request) := grant q (listed q [.han] && sic q) [.asK]

def hanSpec (q : Request) : Prop :=
  After q (fun r => r.entry = .han) ∧ Sic q ∧ q.result = .asK

-- coverage: 1.2.14 | exactHan | Direct sic after han before the middle endings has kit, with liṅ excluded.
-- reading: 1.2.14 | exactHan | Kāśikā with ātmanepada carried forward, on actual han after the vadh substitution stage | Current root identity, affix and following ending, with no extra jhaL test | https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
theorem exactHan : RuleExact "1.2.14" han hanSpec := by
  let r : Root := ⟨.han,.h,[.a,.n],.other⟩
  refine ⟨?_, ⟨⟨[some r],.sic,.ordinary .s,.asK,[],[],some .atmane⟩, by decide +revert⟩,
    ⟨⟨[some r],.ling,.ordinary .s,.asK,[],[],some .atmane⟩, by decide +revert⟩⟩
  intro q
  simp [han, grant_iff, listed_iff, sic_iff, hanSpec, After, and_assoc]

def yam (sense : Meaning) (acts : List Directive) (q : Request) :=
  grant q (afterRoot q (fun r => (r.entry,r.sense) == (Entry.yam,sense)) && sic q) acts

def YamIn (sense : Meaning) (q : Request) : Prop :=
  After q (fun r => r.entry = .yam ∧ r.sense = sense) ∧ Sic q

private theorem yam_iff (sense : Meaning) (acts : List Directive) (q : Request) :
    yam sense acts q = true ↔ YamIn sense q ∧ q.result ∈ acts := by
  have h (r : Root) : ((r.entry,r.sense) == (Entry.yam,sense)) = true ↔
      r.entry = .yam ∧ r.sense = sense := by simp
  simp only [yam, grant_iff, Bool.and_eq_true, after_iff q _ _ h, sic_iff, YamIn]

def disclosureSpec (q : Request) : Prop := YamIn .disclosure q ∧ q.result = .asK
def marriageSpec (q : Request) : Prop :=
  YamIn .marriage q ∧ (q.result = .asK ∨ q.result = .unchanged)

-- coverage: 1.2.15 | exactDisclosure | Middle sic after yam meaning disclosure of another's concealed fault requires kit.
-- reading: 1.2.15 | exactDisclosure | Kāśikā takes gandhana to mean revealing a fault another person conceals, excluding bodily raising | Resolved yam sense, constituent order, suffix and personal ending | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.15.htm
theorem exactDisclosure : RuleExact "1.2.15" (yam .disclosure [.asK]) disclosureSpec := by
  let r : Root := ⟨.yam,.y,[.a,.m],.disclosure⟩
  refine ⟨?_, ⟨⟨[some r],.sic,.ordinary .s,.asK,[],[],some .atmane⟩, by decide +revert⟩,
    ⟨⟨[some r],.sic,.ordinary .s,.unchanged,[],[],some .atmane⟩, by decide +revert⟩⟩
  intro q
  simp [yam_iff, disclosureSpec]

-- coverage: 1.2.16 | exactMarriage | For yam denoting marriage, middle sic optionally receives kit, keeping both branches.
-- reading: 1.2.16 | exactMarriage | Kāśikā takes upayamana as marriage and retains yam, sic and ātmanepada | The actual sense of yam independently of prefix spelling, suffix and personal ending | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.16.htm
theorem exactMarriage : RuleExact "1.2.16" (yam .marriage [.asK,.unchanged]) marriageSpec := by
  let r : Root := ⟨.yam,.y,[.a,.m],.marriage⟩
  refine ⟨?_, ⟨⟨[some r],.sic,.ordinary .s,.unchanged,[],[],some .atmane⟩, by decide +revert⟩,
    ⟨⟨[some r],.ling,.ordinary .s,.asK,[],[],some .atmane⟩, by decide +revert⟩⟩
  intro q
  simp [yam_iff, marriageSpec]

/-- One directive combines both changes in 1.2.17. The output i is
short by the directive tag. All preceding tokens are retained in
order. Ghu covers every prior assignment of that technical label,
including substitutions, independently of how it was obtained. -/
def shorten (q : Request) :=
  afterRoot q fun r =>
    grant q ([Entry.stha,.ghu].contains r.entry && sic q)
      [.asKWithFinalShortI (r.tokens.dropLast ++ [.i])]

def shortSpec (q : Request) : Prop :=
  After q (fun r => (r.entry = .stha ∨ r.entry = .ghu) ∧ Sic q ∧
    ∃ pre last, r.tokens = pre ++ [last] ∧
      q.result = .asKWithFinalShortI (pre ++ [.i]))

private theorem rootEnd (r : Root) (d : Directive) :
    d = .asKWithFinalShortI (r.tokens.dropLast ++ [.i]) ↔
    ∃ pre last, r.tokens = pre ++ [last] ∧ d = .asKWithFinalShortI (pre ++ [.i]) := by
  constructor
  · intro h
    have ne : r.tokens ≠ [] := by simp [Root.tokens]
    exact ⟨_, _, (List.dropLast_concat_getLast ne).symm, h⟩
  · rintro ⟨pre, last, he, hd⟩
    simp [he, hd]

-- coverage: 1.2.17 | exactStha | With middle sic after sthā or any ghu root, replace the final sound by short i and give sic kit together.
-- reading: 1.2.17 | exactStha | Kāśikā on simultaneous antādeśa and kit before ātmanepada endings | Prior ghu designation or sthā identity, root tokens, immediate suffix and following ending | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.17.htm
theorem exactStha : RuleExact "1.2.17" shorten shortSpec := by
  let r : Root := ⟨.stha,.s,[.th,.a],.other⟩
  refine ⟨?_, ⟨⟨[some r],.sic,.ordinary .s,.asKWithFinalShortI [.s,.th,.i],[],[],some .atmane⟩, by decide +revert⟩,
    ⟨⟨[some r],.sic,.ordinary .s,.asK,[],[],some .atmane⟩, by decide +revert⟩⟩
  intro q
  apply after_iff
  intro r
  simp [grant_iff, sic_iff, rootEnd, and_assoc]

def suppress (q : Request) :=
  grant q (q.front == .itAugment && q.suffix == .ktva) [.suppressK]

def setKtva (q : Request) : Prop :=
  q.suffix = .ktva ∧ q.front = .itAugment ∧ q.result = .suppressK

-- coverage: 1.2.18 | exactLoss | Ktvā with iṭ receives the general prohibition of kit, before the mandatory and optional lexical exceptions.
-- reading: 1.2.18 | exactLoss | Kāśikā on the default seṭ prohibition, with the earlier purastādapakarṣa applied as a separate step | Affix and actual iṭ status before any later phonological changes | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.18.htm
theorem exactLoss : RuleExact "1.2.18" suppress setKtva := by
  refine ⟨?_, ⟨⟨[],.ktva,.itAugment,.suppressK,[.k],[],none⟩, by decide⟩,
    ⟨⟨[],.ktva,.ordinary .t,.suppressK,[.k],[],none⟩, by decide⟩⟩
  intro q
  simp [suppress, grant_iff, setKtva, and_assoc, and_left_comm]

/-- The lexical identities here are śīṅ in sleeping, ñiṣvidā in
sweating, ñimidā in moistening, ñikṣvidā in moistening or release,
and ñidhṛṣā in boldness. The actual iṭ branch is required even if
the root admits an alternative without iṭ under other prescriptions. -/
def nistha (q : Request) :=
  grant q (listed q [.sing,.svid,.mid,.ksvid,.dhrs] &&
    [Suffix.kta,.ktavatu].contains q.suffix && q.front == .itAugment) [.suppressK]

def nisthaSpec (q : Request) : Prop :=
  After q (fun r => r.entry = .sing ∨ r.entry = .svid ∨ r.entry = .mid ∨
    r.entry = .ksvid ∨ r.entry = .dhrs) ∧ (q.suffix = .kta ∨ q.suffix = .ktavatu) ∧
    q.front = .itAugment ∧ q.result = .suppressK

-- coverage: 1.2.19 | exactNistha | Both niṣṭhā affixes with iṭ lose kit immediately after one of the five named roots.
-- reading: 1.2.19 | exactNistha | Kāśikā on śīṅ, svid, mid, kṣvid and dhṛṣ, with the inherited seṭ prohibition | Lexical entry, ordered constituents, choice of kta or ktavatu and actual augment | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.19.htm
theorem exactNistha : RuleExact "1.2.19" nistha nisthaSpec := by
  let r : Root := ⟨.svid,.s,[.v,.i,.d],.other⟩
  refine ⟨?_, ⟨⟨[some r],.ktavatu,.itAugment,.suppressK,[.k],[],none⟩, by decide +revert⟩,
    ⟨⟨[some r],.kta,.ordinary .t,.suppressK,[.k],[],none⟩, by decide +revert⟩⟩
  intro q
  simp [nistha, grant_iff, listed_iff, nisthaSpec, After, and_assoc]

/-- Resolve just the explicit protections of 7–8 against the default
of 18. In this comparison, no decision on san is imported. -/
def protectedKtva (q : Request) :=
  if listed q (mrdRoots ++ rudRoots) then fixedKit (mrdRoots ++ rudRoots) [.ktva] q
  else suppress q

theorem exception_priority (q : Request) (hk : q.suffix = .ktva) (hi : q.front = .itAugment) :
    protectedKtva q = true ↔
      if listed q mrdRoots || listed q rudRoots then q.result = .asK
      else q.result = .suppressK := by
  have union : listed q (mrdRoots ++ rudRoots) = (listed q mrdRoots || listed q rudRoots) := by
    unfold listed afterRoot
    cases q.left.getLast?.join <;> simp [Option.any]
  unfold protectedKtva fixedKit
  simp only [union]
  split <;> simp_all [grant_iff, suppress]

/-! ## Number of a designation and its agreeing dependents

Each query concerns one number agreement domain. The dependent list
contains exactly the words sharing the head's grammatical number,
including attributive and predicative agreement. Only modifiers count
towards saviśeṣaṇa. The supplementary exclusions for an explicit
numeral in 1.2.58 and a modified asmad in 1.2.59 are included as
reported in the Kāśikā. We omit the separately reported school usage
of yuṣmad for a teacher. References count the intended denotata,
so a single kind can itself have many instances.

The names in 1.2.60–62 are lexical identities. The use of a name
for a person is a different reference. Astronomical reference
includes the stars outside conjunction with the moon, following
the Nyāsa on 1.2.60.
-/

open Batch.B063 (Count)

inductive Name where
  | asmad | phalguni | prosthapada | punarvasu | visakha | other
  deriving DecidableEq

inductive Reference where
  | kind | stars | other
  deriving DecidableEq

inductive Dependent where
  | numeral | qualifier | predicate
  deriving DecidableEq

inductive Register where
  | ordinary | vedic
  deriving DecidableEq

structure Concord where
  head : Count
  dependents : List Count
  deriving DecidableEq

structure NumberUse where
  name : Name
  meaning : Reference
  references : Nat
  register : Register
  links : List Dependent
  result : Concord

def ordinary : Nat → Option Count
  | 0 => none | 1 => some .sg | 2 => some .du | _ => some .pl

def agree (links : List Dependent) (n : Count) : Concord :=
  ⟨n, links.map fun _ => n⟩

def Agrees (q : NumberUse) : Prop :=
  q.result.dependents.length = q.links.length ∧
  ∀ n ∈ q.result.dependents, n = q.result.head

private theorem matches_iff (q : NumberUse) (n : Count) :
    q.result = agree q.links n ↔ q.result.head = n ∧ Agrees q := by
  have h : q.links.map (fun _ => n) = List.replicate q.links.length n := by
    simp [List.eq_replicate_iff]
  unfold agree
  rw [h]
  clear h
  cases q with
  | mk name m r g links ans =>
    cases ans
    simp only [Concord.mk.injEq, Agrees, List.eq_replicate_iff]
    constructor
    · rintro ⟨rfl,h⟩; exact ⟨rfl,h⟩
    · rintro ⟨rfl,h⟩; exact ⟨rfl,h⟩

def offer (q : NumberUse) (b : Bool) (extra : Count) :=
  let numbers := (ordinary q.references).toList ++ [extra]
  b && (numbers.map (agree q.links)).contains q.result

private theorem offer_iff (q : NumberUse) (b : Bool) (extra : Count) :
    offer q b extra = true ↔ b = true ∧ Agrees q ∧
    (ordinary q.references = some q.result.head ∨ q.result.head = extra) := by
  simp only [offer, Bool.and_eq_true, List.contains_iff_mem, List.mem_map,
    List.mem_append, Option.mem_toList, List.mem_singleton]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨n, hn, h⟩
    obtain ⟨eq, ok⟩ := (matches_iff q n).mp h.symm
    exact ⟨ok, by rw [eq]; exact hn⟩
  · rintro ⟨ok, hn⟩
    exact ⟨q.result.head, hn, ((matches_iff _ _).mpr ⟨rfl,ok⟩).symm⟩

def kind (q : NumberUse) :=
  offer q (q.meaning == .kind && q.references == 1 && !q.links.contains .numeral) .pl

def kindSpec (q : NumberUse) : Prop :=
  q.meaning = .kind ∧ q.references = 1 ∧ Dependent.numeral ∉ q.links ∧
    Agrees q ∧ (q.result.head = .sg ∨ q.result.head = .pl)

-- coverage: 1.2.58 | exactKind | A single kind without explicit numeral admits singular or plural throughout its agreement domain.
-- reading: 1.2.58 | exactKind | Kāśikā on actual class denotation including agreement of non-class modifiers and the reported numeral exclusion | Intended denotation and cardinality, dependent functions, proposed number at every position | https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
theorem exactKind : RuleExact "1.2.58" kind kindSpec := by
  refine ⟨?_, ⟨⟨.other,.kind,1,.ordinary,[.qualifier],⟨.pl,[.pl]⟩⟩, by decide⟩,
    ⟨⟨.other,.kind,1,.ordinary,[.numeral],⟨.pl,[.pl]⟩⟩, by decide⟩⟩
  intro q
  by_cases h : q.references = 1
  · simp [kind, offer_iff, kindSpec, h, ordinary, and_assoc, eq_comm (a := Count.sg)]
  · simp [kind, offer_iff, kindSpec, h]

def speakers (q : NumberUse) :=
  offer q (q.name == .asmad && [1,2].contains q.references &&
    q.links.all (· == .predicate)) .pl

def speakerSpec (q : NumberUse) : Prop :=
  q.name = .asmad ∧ Dependent.numeral ∉ q.links ∧ Dependent.qualifier ∉ q.links ∧
    Agrees q ∧ ((q.references = 1 ∧ (q.result.head = .sg ∨ q.result.head = .pl)) ∨
                (q.references = 2 ∧ (q.result.head = .du ∨ q.result.head = .pl)))

-- coverage: 1.2.59 | exactAsmad | Unmodified asmad with one or two referents admits the corresponding ordinary number and a plural with matching predicates.
-- reading: 1.2.59 | exactAsmad | Kāśikā retains the one-referent use and includes the reported prohibition for modifiers, without the separate yuṣmad usage | Lexeme, cardinality and modifier versus predicate links for the complete agreement proposal | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.59.htm
theorem exactAsmad : RuleExact "1.2.59" speakers speakerSpec := by
  refine ⟨?_, ⟨⟨.asmad,.other,2,.ordinary,[.predicate],⟨.pl,[.pl]⟩⟩, by decide⟩,
    ⟨⟨.asmad,.other,1,.ordinary,[.qualifier,.predicate],⟨.pl,[.pl,.pl]⟩⟩, by decide⟩⟩
  intro q
  have h : q.links.all (· == .predicate) = true ↔
      Dependent.numeral ∉ q.links ∧ Dependent.qualifier ∉ q.links := by
    rw [List.all_eq_true]
    constructor
    · intro hp
      exact ⟨fun hn => by have := hp _ hn; contradiction,
        fun hn => by have := hp _ hn; contradiction⟩
    · rintro ⟨hn,hq⟩ d hd
      cases d <;> first | contradiction | rfl
  by_cases one : q.references = 1
  · simp [speakers, offer_iff, speakerSpec, one, h, ordinary, and_assoc, eq_comm (a := Count.sg)]
  by_cases two : q.references = 2
  · simp [speakers, offer_iff, speakerSpec, two, h, ordinary, and_assoc, eq_comm (a := Count.du)]
  · simp [speakers, offer_iff, speakerSpec, one, two]

def stellar (names : List Name) (vedicOnly : Bool) (extra : Count) (q : NumberUse) :=
  offer q (names.contains q.name && q.meaning == .stars &&
    ordinary q.references == some .du && (!vedicOnly || q.register == .vedic)) extra

def starPair (extra : Count) (q : NumberUse) : Prop :=
  q.meaning = .stars ∧ q.references = 2 ∧ Agrees q ∧
    (q.result.head = .du ∨ q.result.head = extra)

private theorem stellar_iff (names : List Name) (v : Bool) (n : Count) (q : NumberUse) :
    stellar names v n q = true ↔ q.name ∈ names ∧
    (v = false ∨ q.register = .vedic) ∧ starPair n q := by
  have dual : ordinary q.references = some .du ↔ q.references = 2 := by
    match q.references with
    | 0 | 1 | 2 | _ + 3 => simp [ordinary]
  by_cases h : q.references = 2
  · simp [stellar, offer_iff, h, ordinary, starPair, and_comm, and_left_comm, and_assoc, eq_comm (a := Count.du)]
  · simp [stellar, offer_iff, dual, h, starPair]

def twoPairs (q : NumberUse) : Prop :=
  (q.name = .phalguni ∨ q.name = .prosthapada) ∧ starPair .pl q

def vedicPair (name : Name) (q : NumberUse) : Prop :=
  q.name = name ∧ q.register = .vedic ∧ starPair .sg q

-- coverage: 1.2.60 | exactPhalguni | The Phalgunī and Proṣṭhapadā pairs as stars admit dual and plural in either register.
-- reading: 1.2.60 | exactPhalguni | Kāśikā and Nyāsa on the astronomical pair, including stars outside lunar conjunction | Lexical name, reference, actual cardinality and agreeing dependents | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.60.htm
theorem exactPhalguni : RuleExact "1.2.60" (stellar [.phalguni,.prosthapada] false .pl) twoPairs := by
  refine ⟨?_, ⟨⟨.phalguni,.stars,2,.ordinary,[.qualifier],⟨.pl,[.pl]⟩⟩, by decide⟩,
    ⟨⟨.prosthapada,.other,2,.ordinary,[],⟨.pl,[]⟩⟩, by decide⟩⟩
  intro q
  simp [stellar_iff, twoPairs]

-- coverage: 1.2.61 | exactPunarvasu | In Vedic usage two Punarvasu stars admit singular as well as dual.
-- reading: 1.2.61 | exactPunarvasu | Kāśikā retains optionality, dual reference and astronomical use while imposing chandas | Name identity and reference independently, register, cardinality and concord | https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
theorem exactPunarvasu : RuleExact "1.2.61" (stellar [.punarvasu] true .sg) (vedicPair .punarvasu) := by
  refine ⟨?_, ⟨⟨.punarvasu,.stars,2,.vedic,[],⟨.sg,[]⟩⟩, by decide⟩,
    ⟨⟨.punarvasu,.stars,2,.ordinary,[],⟨.sg,[]⟩⟩, by decide⟩⟩
  intro q
  simp [stellar_iff, vedicPair]

-- coverage: 1.2.62 | exactVisakha | The identical Vedic singular and dual option extends to two Viśākhā stars.
-- reading: 1.2.62 | exactVisakha | Kāśikā on the inherited chandas, nakṣatra and dual reference, with the ordinary dual retained | Name, actual reference, register, intended number of referents and agreeing words | https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
theorem exactVisakha : RuleExact "1.2.62" (stellar [.visakha] true .sg) (vedicPair .visakha) := by
  refine ⟨?_, ⟨⟨.visakha,.stars,2,.vedic,[],⟨.du,[]⟩⟩, by decide⟩,
    ⟨⟨.visakha,.other,2,.vedic,[],⟨.sg,[]⟩⟩, by decide⟩⟩
  intro q
  simp [stellar_iff, vedicPair]

/-! ## A mandatory change and literal single retention

At 1.2.63 the names indicate actual astronomical referents, so aliases
such as Puṣya or Sidhya for Tiṣya resolve to the very same referent.
The paired Punarvasu stars form one member with two denotata. A
pending plural is a condition of this operation. A collective
singular therefore receives no instruction from it.

At 1.2.64 the first analysis in the Nyāsa distinguishes the evidence
for likeness from the point of retention. Candidates are uninflected
stems. Their comparison uses the forms they would have *with* the
intended inflection. The input supplies each such realization
independently, including any accent distinctions maintained by the
analysis. We compare the prospective forms and the grammatical slots
themselves. For instance the two mātṛ stems yield different forms
before nominative dual au, and homophonous bhyām endings can represent
different slots. The test here concerns the one intended vibhakti.
The Bālamanoramā's stricter comparison across paradigms is a distinct
interpretation. Joint intention means that all meanings are to be
expressed together. The surviving stem occurrence still awaits actual
inflection.
-/

inductive Star where
  | tisya | punarvasuPair | other
  deriving DecidableEq

inductive Construction where
  | dvandva | other
  deriving DecidableEq

structure Union where
  type : Construction
  members : List Star
  pending : Count
  result : Count

def double (q : Union) :=
  q.type == .dvandva && q.members.length == 2 && q.members.contains .tisya &&
    q.members.contains .punarvasuPair && q.pending == .pl && q.result == .du

def starsSpec (q : Union) : Prop :=
  q.type = .dvandva ∧
    (q.members = [.tisya,.punarvasuPair] ∨ q.members = [.punarvasuPair,.tisya]) ∧
    q.pending = .pl ∧ q.result = .du

-- coverage: 1.2.63 | exactDvandva | In a dvandva of Tiṣya and the Punarvasu pair the pending plural is obligatorily replaced by dual, leaving a collective singular outside the operation.
-- reading: 1.2.63 | exactDvandva | Kāśikā takes nakṣatra to include synonyms and drops the Vedic restriction | Actual astronomical or other referents of the members, compound class, pending number and proposed result | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.63.htm
theorem exactDvandva : RuleExact "1.2.63" double starsSpec := by
  refine ⟨?_, ⟨⟨.dvandva,[.tisya,.punarvasuPair],.pl,.du⟩, by decide⟩,
    ⟨⟨.dvandva,[.tisya,.punarvasuPair],.sg,.du⟩, by decide⟩⟩
  rintro ⟨kind,xs,n,z⟩
  match xs with
  | [] | [_] | _ :: _ :: _ :: _ => simp [double, starsSpec]
  | [x,y] => cases x <;> cases y <;> simp [double, starsSpec, and_assoc]

structure Member where
  occurrence : Nat
  stem : String
  meaning : Nat
  slot : Batch.B063.Case × Count
  /-- Independent realization of this stem in its intended slot. -/
  prospective : String
  deriving DecidableEq

inductive Intent where
  | joint | separate
  deriving DecidableEq

structure Retain where
  mode : Intent
  first : Member
  second : Member
  rest : List Member
  survivors : List Member

def Retain.members (q : Retain) := q.first :: q.second :: q.rest
def Member.key (x : Member) := (x.prospective, x.slot)

def single (q : Retain) :=
  q.mode == .joint &&
  (q.members.all fun x => x.key == q.first.key) &&
  (q.members.map fun x => [x]).contains q.survivors

def survivorSpec (q : Retain) : Prop :=
  q.mode = .joint ∧
  (∀ x ∈ q.members, ∀ y ∈ q.members, x.prospective = y.prospective ∧ x.slot = y.slot) ∧
  ∃ x ∈ q.members, q.survivors = [x]

-- coverage: 1.2.64 | exactSurvivor | Retain one original stem from at least two jointly intended occurrences whose prospective forms and case-number slots coincide, allowing distinct senses.
-- reading: 1.2.64 | exactSurvivor | Kāśikā with Nyāsa's first interpretation, comparing forms under the intended common ending before actual inflection | Occurrences, stems, senses, intended slots, prospective inflected realizations, joint intention and proposed survivors | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.64.htm
theorem exactSurvivor : RuleExact "1.2.64" single survivorSpec := by
  let x : Member := ⟨1,"akṣa",1,(.nom,.du),"akṣau"⟩
  let y : Member := ⟨2,"akṣa",2,(.nom,.du),"akṣau"⟩
  refine ⟨?_, ⟨⟨.joint,x,y,[],[x]⟩, by decide +revert⟩,
    ⟨⟨.joint,x,y,[],[{x with occurrence := 3}]⟩, by decide +revert⟩⟩
  intro q
  simp only [single, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem, List.mem_map, survivorSpec, and_assoc]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨h, z, hz, he⟩
    refine ⟨?_, z, hz, he.symm⟩
    intro u hu v hv
    exact Prod.mk.inj ((h _ hu).trans (h _ hv).symm)
  · rintro ⟨h, z, hz, he⟩
    refine ⟨?_, z, hz, he.symm⟩
    intro u hu
    obtain ⟨hf,hs⟩ := h _ hu q.first List.mem_cons_self
    simp [Member.key, hf, hs]

theorem differentProspects (x y : Member) (h : x.prospective ≠ y.prospective)
    (rest kept : List Member) : single ⟨.joint,x,y,rest,kept⟩ = false := by
  simp [single, Retain.members, Member.key, Ne.symm h]

example :
    let mother : Member := ⟨1,"mātṛ",1,(.nom,.du),"mātarau"⟩
    let measurer : Member := ⟨2,"mātṛ",2,(.nom,.du),"mātārau"⟩
    ∀ kept, single ⟨.joint,mother,measurer,[],kept⟩ = false := by
  intro mother measurer kept
  exact differentProspects mother measurer (by decide +revert) [] kept

example :
    let x : Member := ⟨1,"brāhmaṇa",1,(.instr,.du),"brāhmaṇābhyām"⟩
    let y : Member := ⟨2,"brāhmaṇa",1,(.dat,.du),"brāhmaṇābhyām"⟩
    single ⟨.joint,x,y,[],[x]⟩ = false := by decide

end Panini.Certified.Retention
