import Panini.RuleExact
import Panini.Batch.B151
import Panini.Batch.B152
import Panini.Batch.B153

/-!
# Vowel length and aṅga replacements in 6.4

Readings are keyed to the text of the Kāśikā, also consulted in the
[Puṣpā chapter edition](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/).
These questions test the contribution of the named rule. An exception
can license a different step on the same analysis. Rejection means
that this particular prescription supplies no such result.

The site is the grammatical aṅga presented to the operation. Its
preceding context is not part of the site. SLP1 has one character
per segment (A I U F for ā ī ū ṝ, C for ch, S for ś, z for ṣ).
Quantity tests ask for a live substitution on a short vowel admitting
a long counterpart, or the retention allowed by a stated option or
prohibition. The results precede later sandhi and accent assignment.
-/
namespace Panini.Certified.StemLength
open Batch
abbrev Text := List Char

structure Site where
  left : Text
  target : Char
  right : Text
  result : Text

def Site.old (s : Site) := s.left ++ s.target :: s.right

private def revised (s : Site) : Text :=
  (B151.longAt s.right.length s.old.reverse).reverse

private theorem revised_eq (s : Site) :
    revised s = s.left ++ B151.lengthen s.target :: s.right := by
  have h := B151.longAt_context s.left.reverse s.right.reverse s.target
  rw [List.length_reverse] at h
  simp only [revised, Site.old, List.reverse_append, List.reverse_cons, List.append_assoc,
    List.singleton_append, h]
  simp

def Length (x y : Char) :=
  (x = 'a' ∧ y = 'A') ∨ (x = 'i' ∧ y = 'I') ∨
  (x = 'u' ∧ y = 'U') ∨ (x = 'f' ∧ y = 'F')

def Lengthened (s : Site) :=
  ∃ v, Length s.target v ∧ s.result = s.left ++ v :: s.right

def longRun (s : Site) :=
  ['a','i','u','f'].contains s.target && s.result == revised s

theorem long_iff (s : Site) : longRun s = true ↔ Lengthened s := by
  simp only [longRun, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq,
    revised_eq, List.mem_cons, List.not_mem_nil, or_false, Lengthened, Length]
  constructor
  · rintro ⟨ha|ha|ha|ha, hout⟩ <;> simp [ha, hout, B151.lengthen]
  · rintro ⟨v, (⟨h, rfl⟩|⟨h, rfl⟩|⟨h, rfl⟩|⟨h, rfl⟩), hout⟩ <;>
      simp [h, hout, B151.lengthen]

def eitherRun (s : Site) :=
  ['a','i','u','f'].contains s.target && [s.old, revised s].contains s.result

def EitherLength (s : Site) :=
  ∃ v, Length s.target v ∧
    (s.result = s.left ++ s.target :: s.right ∨ s.result = s.left ++ v :: s.right)

theorem either_iff (s : Site) : eitherRun s = true ↔ EitherLength s := by
  simp only [eitherRun, Bool.and_eq_true, List.contains_iff_mem, revised_eq, List.mem_cons,
    List.not_mem_nil, or_false, Site.old, EitherLength, Length]
  constructor
  · rintro ⟨ha|ha|ha|ha, hout⟩ <;> simp_all [B151.lengthen]
  · rintro ⟨v, (⟨h, rfl⟩|⟨h, rfl⟩|⟨h, rfl⟩|⟨h, rfl⟩), hout⟩ <;>
      simp_all [B151.lengthen]

def Hal (x : Char) := x ∈ "kKgGNcCjJYwWqQRtTdDnpPbBmyrlvSzsh".toList

private theorem after_iff (xs : Text) (p : Char → Bool) :
    xs.getLast?.any p = true ↔ ∃ ys c, xs = ys ++ [c] ∧ p c = true := by
  have ha (o : Option Char) : o.any p = true ↔ ∃ c, o = some c ∧ p c = true := by
    cases o <;> simp
  simp only [ha, List.getLast?_eq_some_iff]
  constructor
  · rintro ⟨c, ⟨ys, h⟩, hc⟩
    exact ⟨ys, c, h, hc⟩
  · rintro ⟨ys, c, h, hc⟩
    exact ⟨c, ⟨ys, h⟩, hc⟩

structure Vocalization where
  site : Site
  source : B151.Source

def vocalRun (q : Vocalization) :=
  q.site.right.isEmpty && q.site.left.getLast?.any B151.consonant &&
    B151.derivedIU q.source [q.site.target] && longRun q.site

def Vocal (q : Vocalization) :=
  q.site.right = [] ∧ (∃ ys c, q.site.left = ys ++ [c] ∧ Hal c) ∧
    ((q.source = .fromY ∧ q.site.target = 'i') ∨
     (q.source = .fromV ∧ q.site.target = 'u')) ∧ Lengthened q.site

-- coverage: 6.4.2 | exactVocal | Lengthen the final vocalization of y or v after a consonant internal to the aṅga.
-- reading: 6.4.2 | exactVocal | Kāśikā and Nyāsa on the carried aṇ restriction and the two uses of aṅga, excluding an external consonant. | Segmented aṅga, source of the candidate vowel and proposed aṅga. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.2.htm
theorem exactVocal : RuleExact "6.4.2" vocalRun Vocal := by
  refine ⟨?_, ⟨⟨⟨['h'],'u',[],['h','U']⟩,.fromV⟩,rfl⟩,
    ⟨⟨⟨[],'u',[],['U']⟩,.fromV⟩,rfl⟩⟩
  intro q
  have hu (v : Char) (k : B151.Source) :
      B151.derivedIU k [v] = true ↔
      (k = .fromY ∧ v = 'i') ∨ (k = .fromV ∧ v = 'u') := by
    cases k <;> by_cases hi : v = 'i' <;> by_cases hv : v = 'u' <;>
      simp_all [B151.derivedIU]
  simp only [vocalRun, Vocal, Bool.and_eq_true, after_iff, hu, long_iff, and_assoc]
  simp [Hal, B151.consonant]


/-! ## Genitive plural and sarvanāmasthāna

The nominative singular su excludes sambuddhi. Su through auṭ
represent the non-neuter strong endings, śi the neuter substitute.
The separate nām constructor is specifically plural ām with nuṭ.
Other cases, including neuter weak forms, belong to other. The
register key is interpreted at the current site (chandas for 5,
nigama for 9). We test 3 before 4–6, and 8 before later specific
restrictions. The prohibitions and both branches are queried separately.
-/

inductive Sup where
  | nam | bareAm | su | au | jas | am | auT | shi | sambuddhi | other
  deriving DecidableEq

def Sup.strong (e : Sup) :=
  [Sup.su,.au,.jas,.am,.auT,.shi].contains e

def Strong (e : Sup) :=
  e = .su ∨ e = .au ∨ e = .jas ∨ e = .am ∨ e = .auT ∨ e = .shi

theorem strong_iff (e : Sup) : e.strong = true ↔ Strong e := by
  simp [Sup.strong, Strong]

structure Nominal where
  stem : Site
  ending : Sup
  vedic : Bool := false

def namRun (q : Nominal) :=
  q.ending == .nam && q.stem.right.isEmpty && longRun q.stem

def Nam (q : Nominal) :=
  q.ending = .nam ∧ q.stem.right = [] ∧ Lengthened q.stem

-- coverage: 6.4.3 | exactNam | Lengthen a final short vowel of the aṅga before genitive plural ām with nuṭ.
-- reading: 6.4.3 | exactNam | Kāśikā drops the preceding aṇ restriction and tests after nuṭ, before the particular numeral and nṛ rules. | Resolved nominal ending and aṅga split at the proposed change, including the resulting stem. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.3.htm
theorem exactNam : RuleExact "6.4.3" namRun Nam := by
  refine ⟨?_, ⟨⟨⟨['k','a','r','t'],'f',[],"kartF".toList⟩,.nam,false⟩,rfl⟩,
    ⟨⟨⟨['k','a','r','t'],'f',[],"kartF".toList⟩,.bareAm,false⟩,rfl⟩⟩
  intro q
  simp [namRun, Nam, long_iff, and_assoc]

private def numerals (q : Nominal) :=
  q.ending == .nam && q.stem.right.isEmpty && q.stem.target == 'f' &&
    [['t','i','s'],['c','a','t','a','s']].contains q.stem.left

def Numerals (q : Nominal) :=
  q.ending = .nam ∧ q.stem.right = [] ∧ q.stem.target = 'f' ∧
    (q.stem.left = ['t','i','s'] ∨ q.stem.left = ['c','a','t','a','s'])

private theorem numerals_iff (q : Nominal) : numerals q = true ↔ Numerals q := by
  simp [numerals, Numerals, and_assoc]

def numeralRun (q : Nominal) :=
  numerals q && !q.vedic && q.stem.result == q.stem.old

def NoLong (q : Nominal) :=
  Numerals q ∧ q.vedic = false ∧ q.stem.result = q.stem.left ++ ['f']

-- coverage: 6.4.4 | exactNoLong | Keep short ṛ in tisṛ and catasṛ before nām in the ordinary register.
-- reading: 6.4.4 | exactNoLong | Kāśikā on the two feminine numeral stems, with the Vedic domain handled by 6.4.5. | Current numeral form, ending after nuṭ, register and proposed aṅga. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.4.htm
theorem exactNoLong : RuleExact "6.4.4" numeralRun NoLong := by
  refine ⟨?_, ⟨⟨⟨"tis".toList,'f',[],"tisf".toList⟩,.nam,false⟩,rfl⟩,
    ⟨⟨⟨"tis".toList,'f',[],"tisF".toList⟩,.nam,false⟩,rfl⟩⟩
  intro q
  simp only [numeralRun, NoLong, Bool.and_eq_true, numerals_iff,
    Bool.not_eq_true, beq_iff_eq, and_assoc]
  apply and_congr_right
  rintro ⟨_,h,k,_⟩
  simp [Site.old,h,k]

def vedicRun (q : Nominal) := numerals q && q.vedic && eitherRun q.stem

def VedicNumerals (q : Nominal) :=
  Numerals q ∧ q.vedic = true ∧
    (q.stem.result = q.stem.left ++ ['f'] ∨ q.stem.result = q.stem.left ++ ['F'])

-- coverage: 6.4.5 | exactVedic | Admit both short and long ṛ before nām in Vedic tisṛ and catasṛ.
-- reading: 6.4.5 | exactVedic | Kāśikā carries both numeral bases and the augmented genitive plural, interpreting ubhayathā as both quantities. | Segmented stem, ending, Vedic usage and proposed result. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.5.htm
theorem exactVedic : RuleExact "6.4.5" vedicRun VedicNumerals := by
  refine ⟨?_, ⟨⟨⟨"catas".toList,'f',[],"catasF".toList⟩,.nam,true⟩,rfl⟩,
    ⟨⟨⟨"catas".toList,'f',[],"catasF".toList⟩,.nam,false⟩,rfl⟩⟩
  intro q
  simp only [vedicRun, VedicNumerals, Bool.and_eq_true, numerals_iff, either_iff, and_assoc]
  apply and_congr_right
  rintro ⟨_,h,k,_⟩
  simp [EitherLength, Length,h,k]

def nrRun (q : Nominal) :=
  q.ending == .nam && q.stem.left == ['n'] && q.stem.target == 'f' &&
    q.stem.right.isEmpty && eitherRun q.stem

def Nr (q : Nominal) :=
  q.ending = .nam ∧ q.stem.left = ['n'] ∧ q.stem.target = 'f' ∧ q.stem.right = [] ∧
    (q.stem.result = ['n','f'] ∨ q.stem.result = ['n','F'])

-- coverage: 6.4.6 | exactNr | Both quantities of final ṛ are available for nṛ before nām in either register.
-- reading: 6.4.6 | exactNr | Kāśikā alternative without carrying chandas, supported by Nyāsa and Laghu-siddhānta-kaumudī. | Stem, ending after nuṭ, proposed stem and unrestricted register. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.6.htm
theorem exactNr : RuleExact "6.4.6" nrRun Nr := by
  refine ⟨?_, ⟨⟨⟨['n'],'f',[],['n','F']⟩,.nam,false⟩,rfl⟩,
    ⟨⟨⟨['n'],'f',[],['n','F']⟩,.bareAm,true⟩,rfl⟩⟩
  intro q
  simp only [nrRun, Nr, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff,
    either_iff, and_assoc]
  apply and_congr_right
  intro
  apply and_congr_right
  intro h
  apply and_congr_right
  intro k
  apply and_congr_right
  intro r
  simp [EitherLength, Length,h,k,r]


def penultRun (guard : Bool) (s : Site) :=
  guard && s.right == ['n'] && longRun s

def Penult (s : Site) :=
  ∃ v, s.right = ['n'] ∧ Length s.target v ∧ s.result = s.left ++ [v,'n']

private theorem penult_iff (b : Bool) (s : Site) :
    penultRun b s = true ↔ b = true ∧ Penult s := by
  by_cases h : s.right = ['n'] <;> simp [penultRun, Penult, h, long_iff, Lengthened]

def nGenRun (q : Nominal) := penultRun (q.ending == .nam) q.stem

def NGen (q : Nominal) := q.ending = .nam ∧ Penult q.stem

-- coverage: 6.4.7 | exactNGen | Lengthen the penultimate vowel of an n-final aṅga before nām while retaining the n at this step.
-- reading: 6.4.7 | exactNGen | Kāśikā contrasts final n with final r and augmented nām with bare ām. | Sup identity after augmentation and the stem split at any proposed target. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.7.htm
theorem exactNGen : RuleExact "6.4.7" nGenRun NGen := by
  refine ⟨?_, ⟨⟨⟨"paYc".toList,'a',['n'],"paYcAn".toList⟩,.nam,false⟩,rfl⟩,
    ⟨⟨⟨"cat".toList,'u',['r'],"catUr".toList⟩,.nam,false⟩,rfl⟩⟩
  intro q
  simp [nGenRun, NGen, penult_iff]

def nStrongRun (q : Nominal) := penultRun q.ending.strong q.stem

def NStrong (q : Nominal) := Strong q.ending ∧ Penult q.stem

-- coverage: 6.4.8 | exactNStrong | Extend n-stem penultimate lengthening to non-sambuddhi sarvanāmasthāna endings.
-- reading: 6.4.8 | exactNStrong | Kāśikā includes neuter śi and excludes singular vocative, before individual restrictions. | Resolved ending including its strong status, stem and proposed result before n deletion. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.8.htm
theorem exactNStrong : RuleExact "6.4.8" nStrongRun NStrong := by
  refine ⟨?_, ⟨⟨⟨"rAj".toList,'a',['n'],"rAjAn".toList⟩,.au,false⟩,rfl⟩,
    ⟨⟨⟨"rAj".toList,'a',['n'],"rAjAn".toList⟩,.sambuddhi,false⟩,rfl⟩⟩
  intro q
  simp only [nStrongRun, NStrong, penult_iff, strong_iff]

def retroflexRun (q : Nominal) :=
  q.ending.strong && q.vedic && q.stem.right == ['n'] &&
    q.stem.left.getLast? == some 'z' && eitherRun q.stem

def Retroflex (q : Nominal) :=
  Strong q.ending ∧ q.vedic = true ∧ q.stem.right = ['n'] ∧
    (∃ body, q.stem.left = body ++ ['z']) ∧ EitherLength q.stem

-- coverage: 6.4.9 | exactRetroflex | In nigama both lengths are admitted for the penultimate vowel after ṣ in an n-stem before a non-sambuddhi strong ending.
-- reading: 6.4.9 | exactRetroflex | Kāśikā applies ṣ-precedence to the vowel, retaining all ending restrictions of 6.4.8. | Vedic context here means nigama, with resolved ending, stem segmentation and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactRetroflex : RuleExact "6.4.9" retroflexRun Retroflex := by
  refine ⟨?_, ⟨⟨⟨"takz".toList,'a',['n'],"takzan".toList⟩,.am,true⟩,rfl⟩,
    ⟨⟨⟨"takz".toList,'a',['n'],"takzan".toList⟩,.am,false⟩,rfl⟩⟩
  intro q
  simp only [retroflexRun, Retroflex, Bool.and_eq_true, strong_iff, beq_iff_eq,
    List.getLast?_eq_some_iff, either_iff, and_assoc]

/-! For 6.4.10 the input records the provenance of the final cluster.
The Nyāsa treats the inherited vā as a restriction to particular
environments, without free optionality. Both kvip examples retain
their short vowels. The n of hiṃs is a genuine part of a cluster
even though it comes from num. For the structural distinction
between a nominal cluster and one belonging to a dhātu, see also
[Central Sanskrit University, section 28.5.5](https://sanskrit.nic.in/msp/upload/digitized_slm_pdf/Acharya/2nd_year/VA_II_01_Path_26_31.pdf#page=63).
A kvip derivative can carry a nominal ending while its ns remains
part of the root. We examine the n before anusvāra and cluster loss.
-/

inductive ClusterSource where
  | nominal
  | mahat
  | radical (root suffix : String)
  deriving DecidableEq

def nsRun (p : Nominal × ClusterSource) :=
  let s := p.1.stem
  let site := match p.2 with
    | .nominal => s.right == ['n','s']
    | .mahat => s.left.reverse.take 3 == ['h','a','m'] &&
        s.target == 'a' && s.right == ['n','t']
    | .radical _ _ => false
  p.1.ending.strong && site && longRun s

def NS (p : Nominal × ClusterSource) :=
  Strong p.1.ending ∧
    ((p.2 = .nominal ∧ p.1.stem.right = ['n','s']) ∨
     (p.2 = .mahat ∧ (∃ xs, p.1.stem.left = xs ++ ['m','a','h']) ∧
       p.1.stem.target = 'a' ∧ p.1.stem.right = ['n','t'])) ∧
    ∃ v, Length p.1.stem.target v ∧
      p.1.stem.result = p.1.stem.left ++ v :: p.1.stem.right

private theorem mah_iff (xs : Text) :
    xs.reverse.take 3 = ['h','a','m'] ↔ ∃ ys, xs = ys ++ ['m','a','h'] := by
  constructor
  · intro h
    have k := List.take_append_drop 3 xs.reverse
    rw [h] at k
    exact ⟨(xs.reverse.drop 3).reverse, by simpa using (congrArg List.reverse k).symm⟩
  · rintro ⟨ys, rfl⟩
    simp

-- coverage: 6.4.10 | exactNS | Before a non-sambuddhi strong ending lengthen the vowel before n in nominal final ns or mahant, excluding a radical ns.
-- reading: 6.4.10 | exactNS | Kāśikā with Nyāsa on restricted vā and the nominal versus dhātu distinction of section 28.5.5, excluding the kvip cases of haṃsay and su-hiṃs. | Current segmented stem, morphological source of the final cluster including mahat after num, ending and proposed result. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.10.htm
theorem exactNS : RuleExact "6.4.10" nsRun NS := by
  refine ⟨?_, ⟨(⟨⟨"mah".toList,'a',['n','t'],"mahAnt".toList⟩,.au,false⟩,.mahat),rfl⟩,
    ⟨(⟨⟨"suh".toList,'i',['n','s'],"suhIns".toList⟩,.au,false⟩,.radical "hiMs" "kvip"),rfl⟩⟩
  rintro ⟨q, src⟩
  cases src <;> simp [nsRun, NS, strong_iff, mah_iff, long_iff, Lengthened, and_assoc]

theorem noRadicalLength (q : Nominal) (root suffix : String) :
    nsRun (q, .radical root suffix) = false := by
  simp [nsRun]

/-- Pre-sandhi analyses of the dual haṃsau and suhiṃsau in the Nyāsa.
Contrast the nominal payāṃsi and the unrelated nt of a participle. -/
theorem clusterControls :
    nsRun (⟨⟨['h'],'a',['n','s'],"hAns".toList⟩,.au,false⟩,.radical "haMsay" "kvip") = false ∧
    nsRun (⟨⟨"suh".toList,'i',['n','s'],"suhIns".toList⟩,.au,false⟩,.radical "hiMs" "kvip") = false ∧
    nsRun (⟨⟨"pay".toList,'a',['n','s'],"payAns".toList⟩,.shi,false⟩,.nominal) = true ∧
    nsRun (⟨⟨"pac".toList,'a',['n','t'],"pacAnt".toList⟩,.au,false⟩,.nominal) = false ∧
    nsRun (⟨⟨"mah".toList,'a',['n','t'],"mahAnt".toList⟩,.sambuddhi,false⟩,.mahat) = false := by
  decide

/-- The source tag identifies an atu-ending suffix including e.g. matup
and ktavatu. Mere -at does not suffice. The dhātu flag distinguishes
a lexical root in as even as a final member of a larger expression.
Observe the stem before num. -/
inductive Origin where
  | atu | root | other
  deriving DecidableEq

def asRun (p : Nominal × Origin) :=
  let s := p.1.stem
  p.1.ending == .su && s.target == 'a' &&
    ((p.2 == .atu && s.right == ['t']) || (p.2 != .root && s.right == ['s'])) &&
    longRun s

def AtuAs (p : Nominal × Origin) :=
  let s := p.1.stem
  p.1.ending = .su ∧ s.target = 'a' ∧
    ((p.2 = .atu ∧ s.right = ['t']) ∨ (p.2 ≠ .root ∧ s.right = ['s'])) ∧
    s.result = s.left ++ 'A' :: s.right

-- coverage: 6.4.14 | exactAtuAs | Lengthen penultimate a in atu derivatives and nonradical as endings before nonvocative su.
-- reading: 6.4.14 | exactAtuAs | Kāśikā includes matup before num and nonmeaningful as, excluding a dhātu in as and mere at without atu. | Resolved ending, morphologically identified suffix or root origin and proposed pre-num stem. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.14.htm
theorem exactAtuAs : RuleExact "6.4.14" asRun AtuAs := by
  refine ⟨?_, ⟨(⟨⟨"gom".toList,'a',['t'],"gomAt".toList⟩,.su,false⟩,.atu),rfl⟩,
    ⟨(⟨⟨"pac".toList,'a',['t'],"pacAt".toList⟩,.su,false⟩,.other),rfl⟩⟩
  intro p
  by_cases h : p.1.stem.target = 'a' <;>
    simp [asRun, AtuAs, h, long_iff, Lengthened, Length, and_assoc]

/-! ## Verbal suffixes

A marker list records effective it properties at this step, including
any inhibition or transfer. The onset is audible after iṭ, so for example
seṭ ktvā starts in i. The kvi identity includes the zero kvip referred
to in the commentary. The query is about a licensed suffix analysis,
not the decision to introduce a given suffix.
-/

inductive Tag where
  | kvi | san | ktva | lyap | shap | ghan | cin | ang | hi | ktic
  | vit | vanip | yak | shyan | unaMan | other
  deriving DecidableEq

structure Affix where
  tag : Tag
  onset : Option Char
  markers : Text

def Affix.kng (a : Affix) := a.markers.any (fun c => c == 'k' || c == 'N')
def Affix.jhal (a : Affix) := a.onset.any B151.jhal
def Affix.strong (a : Affix) := a.tag == .kvi || (a.kng && a.jhal)
def Affix.extended (a : Affix) := a.strong || a.onset.any B151.nasal

def KNg (a : Affix) := 'k' ∈ a.markers ∨ 'N' ∈ a.markers
def Jhal (a : Affix) := ∃ c, a.onset = some c ∧ c ∈ "JBGQDjbgqdKPCWTcwtkpSzsh".toList
def Nasal (c : Char) := c = 'N' ∨ c = 'Y' ∨ c = 'R' ∨ c = 'n' ∨ c = 'm'
def KviOrMarked (a : Affix) := a.tag = .kvi ∨ (KNg a ∧ Jhal a)
def IncludingNasal (a : Affix) := KviOrMarked a ∨ (∃ c, a.onset = some c ∧ Nasal c)

theorem kng_iff (a : Affix) : a.kng = true ↔ KNg a := by
  simp [Affix.kng, KNg, List.any_eq_true, and_or_left, exists_or]

theorem jhal_iff (a : Affix) : a.jhal = true ↔ Jhal a := by
  cases h : a.onset <;> simp [Affix.jhal, h, Jhal, B151.jhal]

theorem nasal_iff (c : Char) : B151.nasal c = true ↔ Nasal c := by
  change ['N','Y','R','n','m'].contains c = true ↔ _
  simp [Nasal]

theorem marked_iff (a : Affix) : a.strong = true ↔ KviOrMarked a := by
  simp only [Affix.strong, KviOrMarked, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, kng_iff, jhal_iff]

theorem extended_iff (a : Affix) : a.extended = true ↔ IncludingNasal a := by
  cases h : a.onset <;> simp [Affix.extended, IncludingNasal, marked_iff, h, nasal_iff]

def kta : Affix := ⟨.other,some 't',['k']⟩
def ktva : Affix := ⟨.ktva,some 't',['k']⟩
def san : Affix := ⟨.san,some 's',['n']⟩
def kvi : Affix := ⟨.kvi,none,['k','p']⟩

structure Verbal where
  stem : Site
  affix : Affix
  replacesIN : Bool := false

def nasalRun (q : Verbal) :=
  q.affix.strong && q.stem.right.length == 1 && q.stem.right.head?.any B151.nasal &&
    longRun q.stem

def FinalNasal (q : Verbal) :=
  KviOrMarked q.affix ∧ (∃ n, q.stem.right = [n] ∧ Nasal n) ∧ Lengthened q.stem

-- coverage: 6.4.15 | exactFinalNasal | Lengthen a penultimate vowel before a final nasal with kvi or a jhal-initial kit or ṅit suffix.
-- reading: 6.4.15 | exactFinalNasal | Kāśikā distinguishes the kvi trigger from marked jhal onset, before later special blocks and deletions. | Aṅga at a candidate vowel, suffix identity, effective markers, actual onset and proposed stem. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.15.htm
theorem exactFinalNasal : RuleExact "6.4.15" nasalRun FinalNasal := by
  refine ⟨?_, ⟨⟨⟨['S'],'a',['m'],"SAm".toList⟩,kta,false⟩,rfl⟩,
    ⟨⟨⟨['S'],'a',['m'],"SAm".toList⟩,⟨.other,some 't',[]⟩,false⟩,rfl⟩⟩
  intro q
  rcases h : q.stem.right with _|⟨c,_|⟨d,xs⟩⟩ <;>
    simp [nasalRun, FinalNasal, marked_iff, long_iff, nasal_iff, h, and_assoc]


def sanRun (q : Verbal) :=
  let s := q.stem
  q.affix.tag == .san && q.affix.jhal &&
    (s.right.isEmpty || (s.target == 'a' &&
      ((s.left == ['h'] && s.right == ['n']) ||
       (q.replacesIN && s.left == ['g'] && s.right == ['m'])))) && longRun s

def SanLong (q : Verbal) :=
  q.affix.tag = .san ∧ Jhal q.affix ∧
    (q.stem.right = [] ∨
      (q.stem.target = 'a' ∧
        ((q.stem.left = ['h'] ∧ q.stem.right = ['n']) ∨
         (q.replacesIN = true ∧ q.stem.left = ['g'] ∧ q.stem.right = ['m'])))) ∧
    Lengthened q.stem

-- coverage: 6.4.16 | exactSan | Lengthen a final vowel or the vowel of han and iṅ-derived gam with jhal-initial san.
-- reading: 6.4.16 | exactSan | Kāśikā restricts gam to the substitute of iṅ, assigning exceptional Vedic length in original gam elsewhere. | Segmented root or vowel-final aṅga, derivational source, san onset and proposed result. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.16.htm
theorem exactSan : RuleExact "6.4.16" sanRun SanLong := by
  refine ⟨?_, ⟨⟨⟨['g'],'a',['m'],"gAm".toList⟩,san,true⟩,rfl⟩,
    ⟨⟨⟨['g'],'a',['m'],"gAm".toList⟩,san,false⟩,rfl⟩⟩
  intro q
  simp [sanRun, SanLong, jhal_iff, long_iff, and_assoc]

private def vary (tag : Tag) (body : Text) (n : Char) (q : Verbal) :=
  q.affix.tag == tag && q.affix.jhal && q.stem.left == body &&
    q.stem.target == 'a' && q.stem.right == [n] && eitherRun q.stem

private theorem vary_iff (t : Tag) (body : Text) (n : Char) (q : Verbal) :
    vary t body n q = true ↔
    q.affix.tag = t ∧ Jhal q.affix ∧ q.stem.left = body ∧
    q.stem.target = 'a' ∧ q.stem.right = [n] ∧
      (q.stem.result = body ++ ['a',n] ∨ q.stem.result = body ++ ['A',n]) := by
  simp only [vary, Bool.and_eq_true, beq_iff_eq, jhal_iff, either_iff, and_assoc]
  apply and_congr_right
  intro
  apply and_congr_right
  intro
  apply and_congr_right
  intro l
  apply and_congr_right
  intro v
  apply and_congr_right
  intro r
  simp [EitherLength, Length, l, v, r]

def TanChoice (q : Verbal) :=
  q.affix.tag = .san ∧ Jhal q.affix ∧ q.stem.left = ['t'] ∧ q.stem.target = 'a' ∧
    q.stem.right = ['n'] ∧ (q.stem.result = ['t','a','n'] ∨ q.stem.result = ['t','A','n'])

-- coverage: 6.4.17 | exactTan | Give tan both tan and tān with jhal-initial san, excluding the iṭ-augmented branch.
-- reading: 6.4.17 | exactTan | Kāśikā carries san and jhal but makes the vowel quantity optional. | Lexical root split at its vowel, actual following suffix with onset after augmentation and proposed root. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactTan : RuleExact "6.4.17" (vary .san ['t'] 'n') TanChoice := by
  exact ⟨vary_iff _ _ _, ⟨⟨⟨['t'],'a',['n'],"tan".toList⟩,san,false⟩,rfl⟩,
    ⟨⟨⟨['t'],'a',['n'],"tAn".toList⟩,⟨.san,some 'i',['n']⟩,false⟩,rfl⟩⟩

def KramChoice (q : Verbal) :=
  q.affix.tag = .ktva ∧ Jhal q.affix ∧ q.stem.left = ['k','r'] ∧ q.stem.target = 'a' ∧
    q.stem.right = ['m'] ∧
    (q.stem.result = ['k','r','a','m'] ∨ q.stem.result = ['k','r','A','m'])

-- coverage: 6.4.18 | exactKram | Give kram short and long a before jhal-initial ktvā, excluding seṭ ktvā and lyap.
-- reading: 6.4.18 | exactKram | Kāśikā takes the option as overriding mandatory length, with lyap replacement already visible. | Split root, resolved suffix identity and onset, proposed pre-junction stem. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.18.htm
theorem exactKram : RuleExact "6.4.18" (vary .ktva ['k','r'] 'm') KramChoice := by
  exact ⟨vary_iff _ _ _, ⟨⟨⟨['k','r'],'a',['m'],"krAm".toList⟩,ktva,false⟩,rfl⟩,
    ⟨⟨⟨['k','r'],'a',['m'],"krAm".toList⟩,⟨.lyap,some 'y',['p','l']⟩,false⟩,rfl⟩⟩

/-! ## Consonantal targets

The rightmost sequence in the first rule contains the actual tuk c
when present. In 21 the target after r is bare ch, so rcch does not
meet the adjacency test. The ū of ūṭ is written after marker removal.
We follow the Kāśikā in including nasal-initial suffixes in 19–20,
and listing only kvi and marked jhal for 21.
-/

structure Final where
  body : Text
  ending : Text
  affix : Affix
  result : Text

private def replaceFinal (q : Final) (c : Char) :=
  let w := (q.body ++ q.ending).reverse
  ((B151.Change.replace q.ending.length c).run w).contains q.result.reverse

private theorem replace_iff (q : Final) (c : Char) :
    replaceFinal q c = true ↔ q.result = q.body ++ [c] := by
  simp [replaceFinal, B151.Change.run]

def pairRun (q : Final) :=
  q.affix.extended &&
    (if q.ending == ['c','C'] then replaceFinal q 'S'
     else q.ending == ['v'] && replaceFinal q 'U')

def Pair (q : Final) :=
  IncludingNasal q.affix ∧
    ((q.ending = ['c','C'] ∧ q.result = q.body ++ ['S']) ∨
     (q.ending = ['v'] ∧ q.result = q.body ++ ['U']))

-- coverage: 6.4.19 | exactPair | Replace cch including tuk by ś and final v by ū under kvi, marked jhal onset or nasal onset.
-- reading: 6.4.19 | exactPair | Kāśikā and Laghu-siddhānta-kaumudī on ordered substitution and the entire tuk cluster, before special 6.4.20–21. | Rightmost stem unit with tuk analyzed, audible suffix onset, markers, identity and proposed stem. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.19.htm
theorem exactPair : RuleExact "6.4.19" pairRun Pair := by
  refine ⟨?_, ⟨⟨['p','r','a'],['c','C'],⟨.other,some 'n',[]⟩,"praS".toList⟩,rfl⟩,
    ⟨⟨['p','r','a'],['C'],kta,"praS".toList⟩,rfl⟩⟩
  intro q
  by_cases h : q.ending = ['c','C'] <;> simp [pairRun, Pair, h, extended_iff, replace_iff]

structure Root where
  name : String
  affix : Affix
  result : Text

private def fuse (w : String) : Text :=
  match w.toList.reverse with
  | 'r' :: 'a' :: 'v' :: xs => xs.reverse ++ ['U','r']
  | 'v' :: _ :: xs => xs.reverse ++ ['U']
  | _ => w.toList

def fusionRun (q : Root) :=
  q.affix.extended && ["jvar","tvar","sriv","av","mav"].contains q.name &&
    q.result == fuse q.name

def Fusion (q : Root) :=
  IncludingNasal q.affix ∧
   ((q.name = "jvar" ∧ q.result = ['j','U','r']) ∨
    (q.name = "tvar" ∧ q.result = ['t','U','r']) ∨
    (q.name = "sriv" ∧ q.result = ['s','r','U']) ∨
    (q.name = "av" ∧ q.result = ['U']) ∨
    (q.name = "mav" ∧ q.result = ['m','U']))

-- coverage: 6.4.20 | exactFusion | Replace v with its adjacent penultimate vowel by one ū in jvar, tvar, sriv, av and mav in all three inherited environments.
-- reading: 6.4.20 | exactFusion | Kāśikā distinguishes the two orders of v and vowel, covering nasal onsets as well as kvi and marked jhal. | Root identity, following affix with onset and markers and proposed unjoined root. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.20.htm
theorem exactFusion : RuleExact "6.4.20" fusionRun Fusion := by
  refine ⟨?_, ⟨⟨"jvar",kta,"jUr".toList⟩,rfl⟩, ⟨⟨"div",kta,"dU".toList⟩,rfl⟩⟩
  intro q
  simp only [fusionRun, Fusion, Bool.and_eq_true, extended_iff, List.contains_iff_mem,
    List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq, and_assoc]
  apply and_congr_right
  intro
  constructor
  · rintro ⟨h|h|h|h|h, k⟩ <;> simp [h] <;> rw [h] at k <;> exact k
  · rintro (⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩) <;> simp [h] <;> exact k

def afterRRun (q : Final) :=
  q.affix.strong && q.body.getLast? == some 'r' &&
    [['C'],['v']].contains q.ending && q.result == q.body

def AfterR (q : Final) :=
  KviOrMarked q.affix ∧ (∃ xs, q.body = xs ++ ['r']) ∧
    (q.ending = ['C'] ∨ q.ending = ['v']) ∧ q.result = q.body

-- coverage: 6.4.21 | exactAfterR | Delete final bare ch or v immediately after r with kvi or marked jhal onset.
-- reading: 6.4.21 | exactAfterR | Kāśikā on bare ch after r without the tuk of 6.4.19, using only the two expressly repeated suffix environments. | Segmented live aṅga, following suffix identity, effective markers and onset, proposed residue. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.21.htm
theorem exactAfterR : RuleExact "6.4.21" afterRRun AfterR := by
  refine ⟨?_, ⟨⟨['m','U','r'],['C'],kta,"mUr".toList⟩,rfl⟩,
    ⟨⟨['m','U','r'],['c','C'],kta,"mUr".toList⟩,rfl⟩⟩
  intro q
  simp [afterRRun, AfterR, marked_iff, List.getLast?_eq_some_iff, and_assoc]

end Panini.Certified.StemLength
