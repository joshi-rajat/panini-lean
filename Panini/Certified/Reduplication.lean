import Panini.RuleExact
import Panini.Batch.B123

/-!
# Scopes of doubling and of saṃprasāraṇa

The numbering is that of tools/sutras.tsv. We use the Kāśikā,
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/

The first three rules govern **how** an operation of this section
copies its input. They are not independent triggers. The inputs here
are the phonological representations visible to the operation, e.g.
after any relevant application of sthānivadbhāva. The Host type gives
an arbitrary one-vowel word or the consonant strings before and after
the first two nuclei with arbitrary continuation from the third vowel.
No restriction on the number of syllables or on cluster length is needed.

For 6.1.3 follow the analysis carrying the initial vowel as ablative.
Only the *first* consonant immediately after that vowel is exempted.
In indr- this exempts n and still copies d. Supplementary proposals
about b, ry, īrṣya, kaṇḍvādi and nominal derivatives in the commentary
are separate from the three sūtras here.
-/
namespace Panini.Certified.Reduplication

open Batch.B123

def Omit (m : List C) (x : C) (xs : List C) : Prop :=
  m = x :: xs ∧ xs ≠ [] ∧ x ∈ [C.n,.d,.r]

def Division (m pre onset : List C) : Prop :=
  (pre = [] ∧ onset = m ∧ ¬ ∃ x xs, Omit m x xs) ∨
    ∃ x, pre = [x] ∧ Omit m x onset

theorem division_ok (m pre onset : List C) :
    cut m = (pre, onset) ↔ Division m pre onset := by
  by_cases hm : ∃ x xs, Omit m x xs
  · obtain ⟨x,xs,hx⟩ := hm
    have ht : cut m = ([x],xs) := by
      obtain ⟨rfl,hne,hin⟩ := hx
      have h : excluded x = true := by simpa [excluded,or_assoc] using hin
      cases xs with
      | nil => contradiction
      | cons _ _ => simp [cut,h]
    rw [ht]
    constructor
    · rintro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact Or.inr ⟨x,rfl,hx⟩
    · rintro (⟨_,_,hn⟩ | ⟨z,rfl,hz⟩)
      · exact False.elim (hn ⟨x,xs,hx⟩)
      · have he := hx.1.symm.trans hz.1
        obtain ⟨rfl,rfl⟩ := List.cons.inj he
        rfl
  · have ht : cut m = ([],m) := by
      match m with
      | [] | [_] => rfl
      | x :: z :: zs =>
        have h : excluded x = false := by
          rw [← Bool.not_eq_true]
          intro hs
          apply hm
          exact ⟨x,z :: zs,rfl,by simp,by simpa [excluded,or_assoc] using hs⟩
        simp [cut,h]
    rw [ht]
    constructor
    · intro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact Or.inl ⟨rfl,rfl,hm⟩
    · rintro (⟨rfl,rfl,_⟩ | ⟨z,_,hz⟩)
      · rfl
      · exact False.elim (hm ⟨z,onset,hz⟩)

structure CopyQuery where
  host : Host
  result : Copies

def secondSite : Host → Bool
  | .many [] _ _ _ _ _ => true
  | _ => false

def licenseCopy (second : Bool) (q : CopyQuery) :=
  secondSite q.host == second && double q.host == q.result

def FirstCopy (q : CopyQuery) : Prop :=
  q.result.pre = [] ∧ q.result.first = q.result.second ∧
    ((q.host = .one q.result.first ∧ q.result.post = []) ∨
      ∃ w tail more,
        q.result.first.onset ≠ [] ∧
        q.host = .many q.result.first.onset q.result.first.vowel
          q.result.first.coda w tail more ∧
        q.result.post = .vow w :: (consonants tail ++ trailing more))

def SecondCopy (q : CopyQuery) : Prop :=
  ∃ v m pre more,
    q.host = .many [] v m q.result.first.vowel q.result.first.coda more ∧
    Division m pre q.result.first.onset ∧
    q.result.pre = .vow v :: consonants pre ∧
    q.result.first = q.result.second ∧ q.result.post = trailing more

private def pac : Host := .one ⟨[.p],.a,[.c]⟩
private def und : Host := .two [] .u [.n,.d] .i [.ss]

-- coverage: 6.1.1 | exactFirst | Copy the whole sole ekāc or the first maximal ekāc of a consonant-initial host, preserving the remainder.
-- reading: 6.1.1 | exactFirst | Kāśikā governing default with the vowel-initial second-ekāc exception of 2, prior to copy simplification. | Phonological host at a doubling site in this section and proposed pair with both flanks. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactFirst : RuleExact "6.1.1" (licenseCopy false) FirstCopy := by
  refine ⟨?_, ⟨⟨pac, double pac⟩, rfl⟩, ⟨⟨und, double und⟩, rfl⟩⟩
  rintro ⟨h,⟨pre,⟨xs,v,ys⟩,b,post⟩⟩
  simp only [licenseCopy,FirstCopy,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨hs,he⟩
    cases h with
    | one z =>
      simp [double,choose] at he
      rcases he with ⟨rfl,rfl,rfl,rfl⟩
      simp
    | many first init mid w tail more =>
      cases first with
      | nil => contradiction
      | cons x rest =>
        simp [double,choose] at he
        rcases he with ⟨rfl,⟨rfl,rfl,rfl⟩,rfl,rfl⟩
        simp
        exact ⟨w,tail,more,by simp⟩
  · rintro ⟨rfl,rfl,⟨rfl,rfl⟩ | ⟨w,tail,more,hx,rfl,rfl⟩⟩
    · exact ⟨rfl,rfl⟩
    · cases xs with
      | nil => contradiction
      | cons _ _ => exact ⟨rfl,by simp [double,choose]⟩

-- coverage: 6.1.2 | exactSecond | For a vowel-initial host with another vowel, copy the second ekāc with exactly the cluster adjustment of 3.
-- reading: 6.1.2 | exactSecond | Kāśikā ablative analysis, retaining the complete second-vowel coda and the unaltered continuation. | Full host at the doubling operation, including any material of a derivative entering the host. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactSecond : RuleExact "6.1.2" (licenseCopy true) SecondCopy := by
  refine ⟨?_, ⟨⟨und, double und⟩,rfl⟩, ⟨⟨pac, double pac⟩,rfl⟩⟩
  rintro ⟨h,out⟩
  simp only [licenseCopy,SecondCopy,Bool.and_eq_true,beq_iff_eq,← division_ok]
  constructor
  · rintro ⟨hs,rfl⟩
    cases h with
    | one _ => contradiction
    | many first v m w tail more =>
      cases first with
      | cons _ _ => contradiction
      | nil => exact ⟨v,m,(cut m).1,more,rfl,rfl,rfl,rfl,rfl⟩
  · rcases out with ⟨front,⟨onset,w,tail⟩,b,post⟩
    dsimp only
    rintro ⟨v,m,pre,more,rfl,hc,rfl,rfl,rfl⟩
    exact ⟨rfl,by simp [double,choose,hc]⟩

/-- The query is the complete intervocalic cluster following the
initial vowel and a proposed split into uncopied and copied material. -/
structure Cluster where
  between : List C
  retained : List C
  copied : List C

def skipRun (q : Cluster) :=
  let parts := cut q.between
  !parts.1.isEmpty && parts == (q.retained,q.copied)

def SkipInitial (q : Cluster) :=
  ∃ x, q.retained = [x] ∧ Omit q.between x q.copied

-- coverage: 6.1.3 | exactCluster | Only an initial n, d or r in a cluster after the initial vowel stays outside the second copy.
-- reading: 6.1.3 | exactCluster | Kāśikā ablative reading of ajādeḥ, testing the sūtra prohibition itself before supplementary vārttikas. | Full cluster in the second-ekāc environment, proposed uncopied and copied parts. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactCluster : RuleExact "6.1.3" skipRun SkipInitial := by
  refine ⟨?_, ⟨⟨[.n,.d,.r],[.n],[.d,.r]⟩,rfl⟩, ⟨⟨[.n],[.n],[]⟩,rfl⟩⟩
  intro q
  simp only [skipRun,SkipInitial,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨h,he⟩
    rcases (division_ok _ _ _).mp he with ⟨hp,_⟩ | hs
    · simp [he,hp] at h
    · exact hs
  · intro h
    have he := (division_ok q.between q.retained q.copied).mpr (Or.inr h)
    refine ⟨?_,he⟩
    obtain ⟨x,hx,_⟩ := h
    simp [he,hx]

/-!
## Designations

A span has a zero-based inclusive start and exclusive end. It selects
an occurrence rather than just a substring. Thus even two identical
copies are distinguishable. Only a pair produced by this section
licenses these two designations. Repetition elsewhere is insufficient.
-/

structure Span where
  first : Nat
  stop : Nat
  deriving DecidableEq, Repr

inductive Source where
  | chapter (pair : Copies)
  | other (w : Text)
  deriving DecidableEq

structure Mark where
  source : Source
  claim : Span

def mark (joint : Bool) (q : Mark) : Bool :=
  match q.source with
  | .other _ => false
  | .chapter d =>
    let body := if joint then d.abhyasta else d.abhyaasa
    q.claim == Span.mk d.pre.length (d.pre ++ body).length

def Abhyasa (q : Mark) :=
  ∃ d, q.source = .chapter d ∧ q.claim.first = d.pre.length ∧
    q.claim.stop = q.claim.first + d.first.text.length

def Abhyasta (q : Mark) :=
  ∃ d, q.source = .chapter d ∧ q.claim.first = d.pre.length ∧
    q.claim.stop + d.post.length = d.text.length

-- coverage: 6.1.4 | exactAbhyasa | Mark the earlier member alone of the pair made in this section as abhyāsa.
-- reading: 6.1.4 | exactAbhyasa | Kāśikā restriction to the pair prescribed in this prakaraṇa, by occurrence. | Origin and full local segmentation of the pair, proposed endpoints. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactAbhyasa : RuleExact "6.1.4" (mark false) Abhyasa := by
  refine ⟨?_, ⟨⟨.chapter (double pac),⟨0,3⟩⟩,rfl⟩,
    ⟨⟨.chapter (double pac),⟨3,6⟩⟩,rfl⟩⟩
  rintro ⟨src,⟨lo,hi⟩⟩
  cases src <;> simp [mark,Abhyasa,Copies.abhyaasa]
  omega

-- coverage: 6.1.5 | exactAbhyasta | The single abhyasta span covers both members of a pair made by these rules.
-- reading: 6.1.5 | exactAbhyasta | Kāśikā collective designation, excluding either member taken alone. | Source of repetition, full segmentation, proposed endpoints. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactAbhyasta : RuleExact "6.1.5" (mark true) Abhyasta := by
  refine ⟨?_, ⟨⟨.chapter (double pac),⟨0,6⟩⟩,rfl⟩,
    ⟨⟨.chapter (double pac),⟨0,3⟩⟩,rfl⟩⟩
  rintro ⟨src,⟨lo,hi⟩⟩
  cases src <;> simp [mark,Abhyasta,Copies.text]
  omega

/-- The adādi entries are lexical identities, not a spelling test.
In particular the root śās is the entry in this sequence. -/
inductive Entry where
  | jaks | jagr | daridra | cakas | sas | didhi | vevi | other
  deriving DecidableEq, Repr

structure Lexical where
  entry : Entry
  form : Text
  claim : Span

def lexicalRun (q : Lexical) :=
  let following := [Entry.jagr,.daridra,.cakas,.sas,.didhi,.vevi]
  (q.entry == .jaks || following.contains q.entry) &&
    !q.form.isEmpty && q.claim == Span.mk 0 q.form.length

def LexicalPair (q : Lexical) :=
  q.entry ≠ .other ∧ q.form ≠ [] ∧ q.claim.first = 0 ∧ q.claim.stop = q.form.length

-- coverage: 6.1.6 | exactJaks | Confer abhyasta on the whole of jakṣ and each of the following six roots, without creating an abhyāsa.
-- reading: 6.1.6 | exactJaks | Kāśikā seven-root reading from jakṣ through vevīṅ, including jāgṛ, daridrā, cakās, śās and dīdhīṅ. | Lexical entry, current root form and proposed abhyasta span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactJaks : RuleExact "6.1.6" lexicalRun LexicalPair := by
  refine ⟨?_, ⟨⟨.jaks,[.con .j,.vow .a,.con .k,.con .ss],⟨0,4⟩⟩,rfl⟩,
    ⟨⟨.other,pac.text,⟨0,3⟩⟩,rfl⟩⟩
  rintro ⟨root,w,⟨lo,hi⟩⟩
  cases root <;> simp [lexicalRun,LexicalPair,List.contains_iff_mem,and_assoc]

/-!
## The designated y of ṣyaṅ

The analysis separates the final feminine affix from preceding material
of arbitrary length, which may itself contain glides. A subordinate
ṣyaṅ is ineligible, but a principal one can be the head of a longer
first constituent. The following word is the *whole* lexical member,
represented before junction. We replace just y by i, leaving coalescence
and lengthening (6.1.108, 6.3.139) to subsequent steps.
-/

structure PairSite where
  kind : Compound
  ending : Formation
  left : Text
  glide : C
  following : Text
  right : Text
  editedLeft : Text

def affixEdit (kind : Compound) (allowed : List Text) (q : PairSite) :=
  q.kind == kind && q.ending == .mainSyang && allowed.contains q.right &&
    q.glide == .y && (glideVowel q.glide).any fun v =>
      (q.left ++ .vow v :: q.following) == q.editedLeft

def Syang (q : PairSite) : Prop :=
  q.ending = .mainSyang ∧ q.glide = .y ∧
    q.editedLeft = q.left ++ .vow .i :: q.following

private theorem affix_ok (kind : Compound) (allowed : List Text) (q : PairSite) :
    affixEdit kind allowed q = true ↔
      q.kind = kind ∧ q.right ∈ allowed ∧ Syang q := by
  by_cases he : q.glide = .y
  · simp [affixEdit, Syang, he, glideVowel, List.contains_iff_mem, and_assoc]
    exact fun _ => by rw [and_left_comm]; simp [eq_comm]
  · simp [affixEdit,Syang,he]

def Kin (q : PairSite) :=
  q.kind = .tatpurusha ∧ (q.right = putra ∨ q.right = pati) ∧ Syang q
def Bandhu (q : PairSite) :=
  q.kind = .bahuvrihi ∧ q.right = bandhu ∧ Syang q

private def gandhi : PairSite :=
  let base : Text := [.con .k,.vow .aa,.con .r,.vow .ii,.con .ss,.vow .a,
    .con .g,.vow .a,.con .n,.con .dh]
  ⟨.tatpurusha,.mainSyang,base,.y,[.vow .aa],putra,base ++ [.vow .i,.vow .aa]⟩

-- coverage: 6.1.13 | exactKin | Replace only the principal ṣyaṅ glide by i before the whole tatpuruṣa member putra or pati.
-- reading: 6.1.13 | exactKin | Kāśikā, allowing a longer left constituent but excluding subordinate ṣyaṅ and composite right members. | Compound kind, suffix provenance, focused segment, flanks and full following word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactKin : RuleExact "6.1.13" (affixEdit .tatpurusha [putra,pati]) Kin := by
  refine ⟨?_,⟨gandhi,rfl⟩,⟨{gandhi with ending := .subordinateSyang},rfl⟩⟩
  intro q
  rw [affix_ok]
  simp [Kin]

-- coverage: 6.1.14 | exactBandhu | In a bahuvrīhi before bandhu alone, replace the y of principal ṣyaṅ by i.
-- reading: 6.1.14 | exactBandhu | Kāśikā, same left restriction as 13 with bandhu taken by word form, apart from the additional mother terms in the vārttika. | Compound, complete members and origin of the focused suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactBandhu : RuleExact "6.1.14" (affixEdit .bahuvrihi [bandhu]) Bandhu := by
  refine ⟨?_,⟨{gandhi with kind := .bahuvrihi, right := bandhu},rfl⟩,
    ⟨{gandhi with right := bandhu},rfl⟩⟩
  intro q
  rw [affix_ok]
  simp [Bandhu]

/-!
## Verbal alternations

In this section B123.vocalise gives the intermediate after the glide
has been vocalized and the following vowel absorbed by 6.1.108.
Consequently śyā → śi here. Subsequent lengthening to śī, changes in
the suffix and final sandhi are separate steps. A proposal is for the
entire root, leaving the prefixes and following affixes in place.

Root tags are the grammatical identities of the listed entries. The
two roots of 23 retain distinct identities although both are now styā.
Prefix order starts with the nearest preverb. Suffix order starts with
the one immediately attached to the root. A yaṅ entry records that
affix at the morphological site, including a yaṅ subsequently lost
by luk. The long ī of kī in 21 is specified even for that case.
-/

inductive Verb where
  | svap | syam | vye | vash | cay | sphay | styai | shtyai
  | shyai | shra | pyay | shvi | hve | other
  deriving DecidableEq, Repr

inductive Affix where
  | ni | cang | san | lit | yang | kta | ktavat | other
  deriving DecidableEq, Repr

inductive Prefix where
  | pra | prati | abhi | ava | ang | sam | other
  deriving DecidableEq, Repr

inductive Meaning where
  | solidification | touch | cooking | other
  deriving DecidableEq, Repr

inductive Object where
  | milk | havis | well | udder | other
  deriving DecidableEq, Repr

structure Context where
  verb : Verb
  affixes : List Affix
  prefixes : List Prefix := []
  sense : Meaning := .other
  referent : Object := .other
  result : Block
  deriving Repr

def intensiveAt (q : Context) := q.affixes.head? == some Affix.yang
def perfectOrIntensive (q : Context) :=
  q.affixes.head?.any [Affix.lit,.yang].contains
def nisthaAt (q : Context) := q.affixes.head?.any [Affix.kta,.ktavat].contains

def Intensive (q : Context) := ∃ tail, q.affixes = .yang :: tail
def LitYang (q : Context) :=
  ∃ first tail, q.affixes = first :: tail ∧ (first = .lit ∨ first = .yang)
def Nistha (q : Context) :=
  ∃ first tail, q.affixes = first :: tail ∧ (first = .kta ∨ first = .ktavat)

private theorem yang_ok (q : Context) : intensiveAt q = true ↔ Intensive q := by
  unfold intensiveAt Intensive
  cases q.affixes <;> simp

private theorem li_ok (q : Context) : perfectOrIntensive q = true ↔ LitYang q := by
  unfold perfectOrIntensive LitYang
  cases q.affixes <;> simp [List.contains_iff_mem]

private theorem nistha_ok (q : Context) : nisthaAt q = true ↔ Nistha q := by
  unfold nisthaAt Nistha
  cases q.affixes <;> simp [List.contains_iff_mem]

def supRoot : Block := ⟨[.s],.u,[.p]⟩
def simRoot : Block := ⟨[.s],.i,[.m]⟩
def viRoot : Block := ⟨[.v],.i,[]⟩

def sleepRun (q : Context) :=
  q.verb == .svap && q.affixes.take 2 == [Affix.ni,.cang] &&
    q.result == vocalise ⟨[.s,.v],.aa,[.p]⟩

def CausativeSleep (q : Context) :=
  q.verb = .svap ∧ (∃ rest, q.affixes = .ni :: .cang :: rest) ∧ q.result = supRoot

-- coverage: 6.1.18 | exactSleep | Vocalize svāp of causative svap to sup before caṅ and before reduplication.
-- reading: 6.1.18 | exactSleep | Kāśikā and Nyāsa take svāpi as ṇyanta svap, distinguishing su with āp. | Root entry and ordered affixes including the causative and caṅ. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactSleep : RuleExact "6.1.18" sleepRun CausativeSleep := by
  refine ⟨?_,⟨⟨.svap,[.ni,.cang],[],.other,.other,supRoot⟩,rfl⟩,
    ⟨⟨.svap,[.ni,.kta],[],.other,.other,supRoot⟩,rfl⟩⟩
  intro q
  have he : vocalise ⟨[.s,.v],.aa,[.p]⟩ = supRoot := rfl
  cases ha : q.affixes with
  | nil => simp [sleepRun,CausativeSleep,ha]
  | cons x xs => cases xs <;> simp [sleepRun,CausativeSleep,ha,he,and_assoc]

def intensiveInput : Verb → Option Block
  | .svap => some svap
  | .syam => some syam
  | .vye => some vye
  | _ => none

def threeRun (q : Context) :=
  intensiveAt q && (intensiveInput q.verb).any fun b => q.result == vocalise b

def Three (q : Context) :=
  Intensive q ∧ ((q.verb = .svap ∧ q.result = supRoot) ∨
    (q.verb = .syam ∧ q.result = simRoot) ∨ (q.verb = .vye ∧ q.result = viRoot))

-- coverage: 6.1.19 | exactThree | Before yaṅ reduce svap, syam and vye to sup, sim and vi respectively.
-- reading: 6.1.19 | exactThree | Kāśikā lexical entries, retaining the first glide v of vye under 37, before subsequent lengthening. | Root entry, affix sequence and proposed reduced root. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactThree : RuleExact "6.1.19" threeRun Three := by
  refine ⟨?_, ⟨⟨.vye,[.yang],[],.other,.other,viRoot⟩,rfl⟩,
    ⟨⟨.vye,[.yang],[],.other,.other,⟨[],.u,[]⟩⟩,rfl⟩⟩
  intro q
  have hs : vocalise svap = supRoot := rfl
  have hm : vocalise syam = simRoot := rfl
  have hv : vocalise vye = viRoot := rfl
  cases hr : q.verb <;> simp [threeRun, Three, yang_ok, hr, intensiveInput,hs,hm,hv]

def vashRun (q : Context) := intensiveAt q && q.verb == .vash && q.result == vash

def VashUnchanged (q : Context) :=
  Intensive q ∧ q.verb = .vash ∧ q.result.text = vash.text

private theorem block_unique (w z : Block) : w.text = z.text ↔ w = z := by
  obtain ⟨xs,v,ys⟩ := w
  obtain ⟨as,w,bs⟩ := z
  unfold Block.text consonants
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  have aux (cs ds : List C) : cs.map Phone.con = ds.map Phone.con ↔ cs = ds := by
    induction cs generalizing ds with
    | nil => cases ds <;> simp
    | cons x xs ih => cases ds <;> simp [ih]
  induction xs generalizing as with
  | nil => cases as <;> simp [aux]
  | cons x xs ih => cases as <;> simp [ih,and_assoc]

-- coverage: 6.1.20 | exactVash | Keep the complete root vaś before yaṅ, overriding vocalization before a ṅit suffix.
-- reading: 6.1.20 | exactVash | Kāśikā, restriction to yaṅ carried from 19. | Lexical entry and immediate morphological suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactVash : RuleExact "6.1.20" vashRun VashUnchanged := by
  refine ⟨?_, ⟨⟨.vash,[.yang],[],.other,.other,vash⟩,rfl⟩,
    ⟨⟨.vash,[.yang],[],.other,.other,vocalise vash⟩,rfl⟩⟩
  intro q
  simp [vashRun,VashUnchanged,yang_ok,block_unique,and_assoc]

def cayRun (q : Context) :=
  q.verb == .cay && intensiveAt q && q.result == Block.mk [.k] .ii []

def Ki (q : Context) :=
  q.verb = .cay ∧ Intensive q ∧ q.result.text = [.con .k,.vow .ii]

-- coverage: 6.1.21 | exactCay | Replace cāy as a whole with long-vowel kī in the yaṅ derivation.
-- reading: 6.1.21 | exactCay | Kāśikā cāyṛ in praise or observation, including yaṅ-luk. | Root entry and ordered morphological affixes before any loss of yaṅ. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactCay : RuleExact "6.1.21" cayRun Ki := by
  refine ⟨?_,⟨⟨.cay,[.yang],[],.other,.other,⟨[.k],.ii,[]⟩⟩,rfl⟩,
    ⟨⟨.cay,[.yang],[],.other,.other,⟨[.k],.i,[]⟩⟩,rfl⟩⟩
  intro q
  have he := block_unique q.result ⟨[.k],.ii,[]⟩
  simp only [cayRun,Ki,Bool.and_eq_true,beq_iff_eq,yang_ok,and_assoc,← he]
  rfl

def sphayRun (q : Context) :=
  q.verb == .sphay && nisthaAt q && q.result == Block.mk [.s,.ph] .ii []

def Sphi (q : Context) :=
  q.verb = .sphay ∧ Nistha q ∧ q.result.text = [.con .s,.con .ph,.vow .ii]

-- coverage: 6.1.22 | exactSphay | Replace sphāy with sphī in both niṣṭhā contexts.
-- reading: 6.1.22 | exactSphay | Kāśikā whole substitution before kta or ktavatu, without transfer to ktin. | Lexical identity and actual affix sequence. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactSphay : RuleExact "6.1.22" sphayRun Sphi := by
  refine ⟨?_,⟨⟨.sphay,[.ktavat],[],.other,.other,⟨[.s,.ph],.ii,[]⟩⟩,rfl⟩,
    ⟨⟨.sphay,[.other],[],.other,.other,⟨[.s,.ph],.ii,[]⟩⟩,rfl⟩⟩
  intro q
  have he := block_unique q.result ⟨[.s,.ph],.ii,[]⟩
  simp only [sphayRun,Sphi,Bool.and_eq_true,beq_iff_eq,nistha_ok,and_assoc,← he]
  rfl

def styaRun (q : Context) :=
  nisthaAt q && [Verb.styai,.shtyai].contains q.verb &&
    q.prefixes.getLast? == some Prefix.pra &&
    q.result == vocalise ⟨[.s,.t,.y],.aa,[]⟩

def Stya (q : Context) :=
  Nistha q ∧ (q.verb = .styai ∨ q.verb = .shtyai) ∧
    (∃ inside, q.prefixes = inside ++ [.pra]) ∧ q.result = ⟨[.s,.t],.i,[]⟩

-- coverage: 6.1.23 | exactStya | Both roots yielding styā vocalize y in a pra-initial complex before niṣṭhā.
-- reading: 6.1.23 | exactStya | Kāśikā outermost pra, allowing intervening preverbs as in pra-sam-styā. | Lexical identity after convergence, ordered preverb and suffix sequences. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactStya : RuleExact "6.1.23" styaRun Stya := by
  refine ⟨?_,⟨⟨.styai,[.kta],[.other,.pra],.other,.other,⟨[.s,.t],.i,[]⟩⟩,rfl⟩,
    ⟨⟨.shtyai,[.kta],[.other],.other,.other,⟨[.s,.t],.i,[]⟩⟩,rfl⟩⟩
  intro q
  have he : vocalise ⟨[.s,.t,.y],.aa,[]⟩ = ⟨[.s,.t],.i,[]⟩ := rfl
  simp [styaRun,Stya,nistha_ok,List.contains_iff_mem,List.getLast?_eq_some_iff,he,and_assoc]

/-!
For śyā, 24 and 25 describe the positive license. In the two
meanings of 24, the vocalized outcome remains available under
abhi and ava. Rule 26 also licenses retention there, and supplies both
outcomes in other meanings. We follow the Kāśikā's endorsement of
the inner abhi/ava constituent even inside sam-abhi or sam-ava.
The Nyāsa also gives both outcomes for abhi-sam-śyā and ava-sam-śyā,
explaining pūrva as in 23. Thus one looks for a constituent formed
with abhi or ava as its first preverb. That constituent may include
intervening preverbs and can in turn be governed by further preverbs.
In nearest-first order, the split in ByOption leaves the intervening
preverbs on the left and any further outer preverbs on the right.
-/

def shya : Block := ⟨[.sh,.y],.aa,[]⟩
def shi : Block := ⟨[.sh],.i,[]⟩

def shyaBase (q : Context) := q.verb == .shyai && nisthaAt q
def shyaSense (q : Context) :=
  [Meaning.solidification,.touch].contains q.sense
def afterPrati (q : Context) := q.prefixes.head? == some Prefix.prati
def optionalPrefix (q : Context) := q.prefixes.contains .abhi || q.prefixes.contains .ava

def senseRun (q : Context) :=
  shyaBase q && shyaSense q && q.result == vocalise shya
def pratiRun (q : Context) :=
  shyaBase q && afterPrati q && q.result == vocalise shya
def optionalRun (q : Context) :=
  shyaBase q && optionalPrefix q && [shya,vocalise shya].contains q.result

def ShyaSite (q : Context) := q.verb = .shyai ∧ Nistha q

def BySense (q : Context) :=
  ShyaSite q ∧ (q.sense = .solidification ∨ q.sense = .touch) ∧ q.result = shi
def ByPrati (q : Context) :=
  ShyaSite q ∧ (∃ outer, q.prefixes = .prati :: outer) ∧ q.result = shi
def ByOption (q : Context) :=
  ShyaSite q ∧ (∃ inner outer, q.prefixes = inner ++ .abhi :: outer ∨
      q.prefixes = inner ++ .ava :: outer) ∧
    (q.result = shya ∨ q.result = shi)

private theorem shya_ok (q : Context) : shyaBase q = true ↔ ShyaSite q := by
  simp [shyaBase,ShyaSite,nistha_ok]

private theorem shi_eq : vocalise shya = shi := rfl

private def wind : Context := ⟨.shyai,[.kta],[],.touch,.other,shi⟩

-- coverage: 6.1.24 | exactSense | Niṣṭhā of śyai admits vocalization for hardening from liquid or a tactile quality.
-- reading: 6.1.24 | exactSense | Kāśikā including the tactile property and its bearer, positive outcome still licensed under the option in 26. | Root, immediate suffix and sense including liquid-to-solid transition. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactSense : RuleExact "6.1.24" senseRun BySense := by
  refine ⟨?_,⟨wind,rfl⟩,⟨{wind with sense := .other},rfl⟩⟩
  intro q
  simp [senseRun,BySense,shyaSense,shya_ok,shi_eq,List.contains_iff_mem,and_assoc]

-- coverage: 6.1.25 | exactPrati | Direct prati before śyai extends the niṣṭhā change to every meaning.
-- reading: 6.1.25 | exactPrati | Kāśikā unrestricted sense after prati, retaining niṣṭhā. | Root and ordered affixes and preverbs. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactPrati : RuleExact "6.1.25" pratiRun ByPrati := by
  refine ⟨?_,⟨{wind with sense := .other, prefixes := [.prati]},rfl⟩,
    ⟨{wind with sense := .other, prefixes := [.prati], result := shya},rfl⟩⟩
  intro q
  cases hp : q.prefixes <;> simp [pratiRun,ByPrati,afterPrati,shya_ok,shi_eq,hp,and_assoc]

-- coverage: 6.1.26 | exactAbhiAva | Before niṣṭhā, abhi or ava permits both śyā and śi in all senses, even those of 24.
-- reading: 6.1.26 | exactAbhiAva | Kāśikā ubhayatravibhāṣā and Nyāsa on pūrva, including abhi or ava either side of sam. | Root, nearest-first preverbs, affixes and proposed intermediate. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.26.htm
theorem exactAbhiAva : RuleExact "6.1.26" optionalRun ByOption := by
  refine ⟨?_,⟨{wind with prefixes := [.abhi,.other], result := shya},rfl⟩,
    ⟨{wind with prefixes := [.prati], result := shya},rfl⟩⟩
  intro q
  simp only [optionalRun,ByOption,optionalPrefix,shya_ok,shi_eq,Bool.and_eq_true,
    Bool.or_eq_true,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,and_assoc,
    exists_or,← List.mem_iff_append]

/-- The two outcomes hold for each order, before ī lengthening and
the independent operations on kta. -/
private def both (ps : List Prefix) :=
  optionalRun {wind with prefixes := ps, result := shya} &&
  optionalRun {wind with prefixes := ps, result := shi}

example : both [.sam,.abhi] = true := rfl
example : both [.sam,.ava] = true := rfl
example : both [.abhi,.sam] = true := rfl
example : both [.ava,.sam] = true := rfl
example : both [.sam] = false := rfl
example : optionalRun {wind with prefixes := [.sam,.abhi], affixes := [.other]} = false := rfl

/-! In 27 the lexicalized outcome is the kta stem itself.
The first ṇi still expresses cooking. A second ṇi introduces the
external instigator and is outside this prescription. -/

structure Cooking where
  verb : Verb
  affixes : List Affix
  sense : Meaning
  referent : Object
  result : Text

def cooked (q : Cooking) :=
  q.verb == .shra && q.sense == .cooking &&
    [Object.milk,.havis].contains q.referent &&
    (match q.affixes with
     | .kta :: _ | .ni :: .kta :: _ => true
     | _ => false) &&
    q.result == (vocalise ⟨[.sh,.r],.aa,[]⟩).text ++ [.con .t,.vow .a]

def Shrita (q : Cooking) :=
  q.verb = .shra ∧ q.sense = .cooking ∧
    (q.referent = .milk ∨ q.referent = .havis) ∧
    (∃ rest, q.affixes = .kta :: rest ∨ q.affixes = .ni :: .kta :: rest) ∧
    q.result = [.con .sh,.vow .rv,.con .t,.vow .a]

private def milk : Cooking :=
  ⟨.shra,[.ni,.kta],.cooking,.milk,[.con .sh,.vow .rv,.con .t,.vow .a]⟩

-- coverage: 6.1.27 | exactCooked | Derive śṛta from śrā with kta for cooked milk or oblation, with zero or one ṇi.
-- reading: 6.1.27 | exactCooked | Kāśikā distributed option, obligatory in those two uses and absent for a second causative or another food. | Root identity, ordered affixes, cooking sense and object of cooking. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactCooked : RuleExact "6.1.27" cooked Shrita := by
  refine ⟨?_, ⟨milk,rfl⟩, ⟨{milk with affixes := [.ni,.ni,.kta]},rfl⟩⟩
  intro q
  have he : (vocalise ⟨[.sh,.r],.aa,[]⟩).text ++ [.con .t,.vow .a] =
      [.con .sh,.vow .rv,.con .t,.vow .a] := rfl
  cases ha : q.affixes with
  | nil => simp [cooked,Shrita,ha]
  | cons first rest =>
    cases first <;> simp [cooked,Shrita,ha,List.contains_iff_mem,he,and_assoc]
    cases rest with
    | nil => simp
    | cons next _ => cases next <;> simp

def piRoot : Block := ⟨[.p],.ii,[]⟩

def specialPyay (q : Context) :=
  match q.prefixes with
  | [] => true
  | .ang :: _ => [Object.well,.udder].contains q.referent
  | _ => false

def pyayPartRun (q : Context) :=
  q.verb == .pyay && nisthaAt q && specialPyay q && q.result == piRoot

def pyayPairRun (q : Context) :=
  q.verb == .pyay && perfectOrIntensive q && q.result == piRoot

def Pina (q : Context) :=
  q.verb = .pyay ∧ Nistha q ∧
    (q.prefixes = [] ∨ ((∃ outer, q.prefixes = .ang :: outer) ∧
      (q.referent = .well ∨ q.referent = .udder))) ∧
    q.result.text = [.con .p,.vow .ii]

def Pi (q : Context) :=
  q.verb = .pyay ∧ LitYang q ∧ q.result.text = [.con .p,.vow .ii]

private theorem pi_ok (b : Block) : (b == piRoot) = true ↔ b.text = [.con .p,.vow .ii] := by
  rw [beq_iff_eq, ← block_unique]
  rfl

private def udder : Context := ⟨.pyay,[.kta],[.ang],.other,.udder,piRoot⟩

-- coverage: 6.1.28 | exactPyayPart | Niṣṭhā pyāy takes pī unprefixed, or after āṅ for andhu or ūdhas.
-- reading: 6.1.28 | exactPyayPart | Kāśikā vyavasthitavibhāṣā, taking āṅ as the preverb immediately before the root and the exceptions as well or udder. | Root, affix and prefix sequences, referent being described. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactPyayPart : RuleExact "6.1.28" pyayPartRun Pina := by
  refine ⟨?_,⟨udder,rfl⟩,⟨{udder with referent := .other},rfl⟩⟩
  intro q
  simp only [pyayPartRun,Pina,Bool.and_eq_true,nistha_ok,pi_ok,and_assoc]
  cases hp : q.prefixes with
  | nil => simp [specialPyay,hp]
  | cons ps _ => cases ps <;> simp [specialPyay,hp,List.contains_iff_mem]

-- coverage: 6.1.29 | exactPyayPair | Pyāy takes pī invariably before liṭ or yaṅ regardless of preverb and referent.
-- reading: 6.1.29 | exactPyayPair | Kāśikā stops the preceding vibhāṣā, applying pī before doubling. | Lexical entry and sequence of affixes. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactPyayPair : RuleExact "6.1.29" pyayPairRun Pi := by
  refine ⟨?_,⟨{udder with affixes := [.lit], referent := .other},rfl⟩,⟨udder,rfl⟩⟩
  intro q
  simp only [pyayPairRun,Pi,Bool.and_eq_true,li_ok,pi_ok,and_assoc]
  simp

/-!
## Joint choice before copying

These results include the next two raw occurrences to expose the scope
of the option. No mixed pair is generated. In particular the perfect
abhyāsa of an unreduced śvi cannot independently acquire u by 6.1.17.
They precede subsequent effects of grade and copy simplification.
-/

structure Prospective where
  verb : Verb
  affixes : List Affix
  result : Block × Block

def shvi : Block := ⟨[.sh,.v],.i,[]⟩
def shu : Block := ⟨[.sh],.u,[]⟩
def hve : Block := ⟨[.h,.v],.e,[]⟩
def hu : Block := ⟨[.h],.u,[]⟩

def paired (b : Block) : Block × Block :=
  let d := double (.one b)
  (d.first,d.second)

def shviChoice (q : Prospective) :=
  q.verb == .shvi && ([shvi,vocalise shvi].map paired).contains q.result

def immediateNi (xs : List Affix) :=
  match xs with
  | .ni :: .san :: _ | .ni :: .cang :: _ => true
  | _ => false

def niRun (q : Prospective) := immediateNi q.affixes && shviChoice q
def directRun (q : Prospective) :=
  q.affixes.head?.any [Affix.lit,.yang].contains && shviChoice q

def hveRun (q : Prospective) :=
  immediateNi q.affixes && q.verb == .hve && paired (vocalise hve) == q.result

def BeforeSanCang (xs : List Affix) :=
  ∃ next rest, xs = .ni :: next :: rest ∧ (next = .san ∨ next = .cang)

def OptionalShu (q : Prospective) :=
  q.verb = .shvi ∧ (q.result = (shvi,shvi) ∨ q.result = (shu,shu))

def DirectShvi (q : Prospective) :=
  (∃ rest, q.affixes = .lit :: rest ∨ q.affixes = .yang :: rest) ∧ OptionalShu q
def CausativeShvi (q : Prospective) :=
  BeforeSanCang q.affixes ∧ OptionalShu q
def CausativeHve (q : Prospective) :=
  BeforeSanCang q.affixes ∧ q.verb = .hve ∧ q.result = (hu,hu)

private theorem ni_ok (xs : List Affix) : immediateNi xs = true ↔ BeforeSanCang xs := by
  cases xs with
  | nil => simp [immediateNi,BeforeSanCang]
  | cons first rest =>
    cases first <;> simp [immediateNi,BeforeSanCang]
    cases rest with
    | nil => simp
    | cons next _ => cases next <;> simp

private theorem shu_ok (q : Prospective) : shviChoice q = true ↔ OptionalShu q := by
  have he : vocalise shvi = shu := rfl
  simp [shviChoice,OptionalShu,List.contains_iff_mem,he]
  intro _
  rfl

-- coverage: 6.1.30 | exactShvi | In liṭ and yaṅ choose śvi or śu jointly for both raw copies, never for just one.
-- reading: 6.1.30 | exactShvi | Kāśikā ubhayatravibhāṣā even for kit liṭ, excluding an independent 17 when the root stays śvi. | Lexical entry, suffix sequence and proposed raw pair before further copy edits. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactShvi : RuleExact "6.1.30" directRun DirectShvi := by
  refine ⟨?_,⟨⟨.shvi,[.lit],shu,shu⟩,rfl⟩,⟨⟨.shvi,[.lit],shu,shvi⟩,rfl⟩⟩
  intro q
  cases ha : q.affixes <;> simp [directRun,DirectShvi,ha,shu_ok,List.contains_iff_mem,exists_or]

-- coverage: 6.1.31 | exactShviNi | The two śvi alternatives extend to ṇi followed immediately by san or caṅ.
-- reading: 6.1.31 | exactShviNi | Kāśikā before causative grade, with the vocalized basis visible for doubling. | Root and ordered suffixes, proposed raw pair. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactShviNi : RuleExact "6.1.31" niRun CausativeShvi := by
  refine ⟨?_,⟨⟨.shvi,[.ni,.san],shvi,shvi⟩,rfl⟩,
    ⟨⟨.shvi,[.ni,.other,.san],shu,shu⟩,rfl⟩⟩
  intro q
  simp [niRun,CausativeShvi,ni_ok,shu_ok]

-- coverage: 6.1.32 | exactHveNi | Hve in the same ṇi with san or caṅ environment obligatorily supplies hu for doubling.
-- reading: 6.1.32 | exactHveNi | Kāśikā, restatement ends optionality, before yuk and grade, excluding an intervening affix. | Root identity, suffixes in order and proposed raw pair. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactHveNi : RuleExact "6.1.32" hveRun CausativeHve := by
  refine ⟨?_,⟨⟨.hve,[.ni,.cang],hu,hu⟩,rfl⟩,
    ⟨⟨.hve,[.ni,.cang],hve,hve⟩,rfl⟩⟩
  intro q
  have he : paired (vocalise hve) = (hu,hu) := rfl
  simp [hveRun,CausativeHve,ni_ok,he,and_assoc]
  intro _ _
  exact eq_comm

/-!
## Triggers for copying

Return to the regular copy operation of 1–3. The ādeśa visible at
this step has already been determined. For example 11 takes the input
following the applicable ṇi deletion and shortening, with any material
restored for copying by 1.1.59. In 9 the relevant affix is *inside*
the host. In 8, 10 and 11 the conditioning analysis follows it. Ślu
is a specific morphological disappearance and cannot be inferred just
from absence of audible material. The three exceptional entries of
12 are excluded only with kvasu, independently of later inflection.

A root stage has no previous copy. A copied stage already has an
abhyāsa. A root carrying just the lexical designation of 6 remains
eligible. We include the general Vedic option reported ad 8 for this
section. Specific additional lexicalized formations are distinct from
this regular operation.
-/

inductive LiEntry where | dash | sah | mih | other
  deriving DecidableEq, Repr

inductive Outside where | lit | kvasu | shlu | cang | other
  deriving DecidableEq, Repr

inductive Inside where | san | yang | other
  deriving DecidableEq, Repr

structure Doubling where
  input : Stage
  entry : LiEntry
  outside : Outside
  inside : Inside
  vedic : Bool
  output : Stage

def choices (vedic : Bool) (s : Stage) : List Stage :=
  match s with
  | .root _ h => .copied (double h) :: (if vedic then [s] else [])
  | _ => []

def perform (test : Doubling → Bool) (q : Doubling) :=
  test q && (choices q.vedic q.input).contains q.output

def Formed (h : Host) (out : Stage) :=
  ∃ d, out = .copied d ∧ (FirstCopy ⟨h,d⟩ ∨ SecondCopy ⟨h,d⟩)

def Regular (q : Doubling) :=
  ∃ index h, q.input = .root index h ∧
    (Formed h q.output ∨ (q.vedic = true ∧ q.output = q.input))

private theorem formation_ok (h : Host) (out : Stage) :
    Formed h out ↔ out = .copied (double h) := by
  simp only [Formed,← exactFirst.iff_spec,← exactSecond.iff_spec,licenseCopy,
    Bool.and_eq_true,beq_iff_eq]
  cases secondSite h <;> simp

private theorem choices_ok (q : Doubling) :
    (choices q.vedic q.input).contains q.output = true ↔ Regular q := by
  cases hs : q.input <;> cases hv : q.vedic <;>
    simp [Regular,hs,hv,choices,List.contains_iff_mem,formation_ok]
  all_goals
    constructor
    · intro h
      exact ⟨_,_,⟨rfl,rfl⟩,h⟩
    · rintro ⟨_,_,⟨rfl,rfl⟩,h⟩
      exact h

def litSite (q : Doubling) :=
  match q.outside with
  | .lit => true
  | .kvasu => ![LiEntry.dash,.sah,.mih].contains q.entry
  | _ => false

def sanYangSite (q : Doubling) := [Inside.san,.yang].contains q.inside
def shluSite (q : Doubling) := q.outside == .shlu
def cangSite (q : Doubling) := q.outside == .cang

def Perfect (q : Doubling) :=
  (q.outside = .lit ∨ (q.outside = .kvasu ∧ q.entry = .other)) ∧ Regular q

def SanYang (q : Doubling) :=
  (q.inside = .san ∨ q.inside = .yang) ∧ Regular q

def Shlu (q : Doubling) := q.outside = .shlu ∧ Regular q
def Cang (q : Doubling) := q.outside = .cang ∧ Regular q

private def sample (h : Host) (outer : Outside) (inner : Inside) : Doubling :=
  ⟨.root 0 h,.other,outer,inner,false,.copied (double h)⟩

-- coverage: 6.1.8 | exactLit | In the perfect double the selected ekāc of a root without an abhyāsa, except for the three kvasu exceptions.
-- reading: 6.1.8 | exactLit | Kāśikā regular doubling with 1–3, the Vedic option and exclusion of dāś, sah and mih before kvasu in 12. | Grammatical stage, effective host, perfect analysis, lexical identity and register. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactLit : RuleExact "6.1.8" (perform litSite) Perfect := by
  refine ⟨?_, ⟨sample pac .lit .other,rfl⟩,
    ⟨{sample pac .lit .other with input := .copied (double pac)},rfl⟩⟩
  intro q
  simp only [perform,Perfect,Bool.and_eq_true,choices_ok]
  apply and_congr_left
  intro _
  unfold litSite
  cases he : q.entry <;> cases ho : q.outside <;> decide

-- coverage: 6.1.9 | exactSanYang | Apply the regular copy to the san- or yaṅ-ending derived root without a prior abhyāsa.
-- reading: 6.1.9 | exactSanYang | Kāśikā genitive interpretation including the derivative in the host, 1–3 and the Vedic option. | Current root stage and host including material visible for copying, terminal affix and register. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactSanYang : RuleExact "6.1.9" (perform sanYangSite) SanYang := by
  refine ⟨?_, ⟨sample und .other .san,rfl⟩,
    ⟨{sample und .other .san with input := .nonverbal und.text},rfl⟩⟩
  intro q
  rw [perform,Bool.and_eq_true,choices_ok]
  simp [sanYangSite,SanYang,List.contains_iff_mem]

-- coverage: 6.1.10 | exactShlu | Double the regular ekāc of a root without an abhyāsa in the ślu environment.
-- reading: 6.1.10 | exactShlu | Kāśikā, ślu specifically, with both regular selection patterns and the Vedic option. | Current root stage, effective host, morphological deletion and register. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactShlu : RuleExact "6.1.10" (perform shluSite) Shlu := by
  let host := Host.one ⟨[.h],.u,[]⟩
  refine ⟨?_,⟨sample host .shlu .other,rfl⟩,⟨sample host .other .other,rfl⟩⟩
  intro q
  simp only [perform,shluSite,Shlu,choices_ok,Bool.and_eq_true,beq_iff_eq]

-- coverage: 6.1.11 | exactCang | Double the regular ekāc of a root without abhyāsa before caṅ.
-- reading: 6.1.11 | exactCang | Kāśikā after applicable deletion and shortening, including the second-ekāc case and Vedic option. | Root stage and copy-visible representation with any sthānivad effect, following caṅ analysis and register. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactCang : RuleExact "6.1.11" (perform cangSite) Cang := by
  refine ⟨?_,⟨sample pac .cang .other,rfl⟩,
    ⟨{sample pac .cang .other with output := .root 0 pac},rfl⟩⟩
  intro q
  simp only [perform,cangSite,Cang,choices_ok,Bool.and_eq_true,beq_iff_eq]
end Panini.Certified.Reduplication
