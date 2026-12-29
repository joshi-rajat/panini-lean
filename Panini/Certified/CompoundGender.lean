import Panini.RuleExact
import Panini.Batch.B028
import Panini.Batch.B029

/-!
# Local effects of Aṣṭādhyāyī 2.4

Kāśikāvṛtti, Puṣpā transcription, chapter 2, fourth pāda, checked
against the sūtras in the 3983-entry recension. Rule numbers refer to
that text. The event tested is a contribution of the specified rule.
An empty output list leaves other rules free to operate. A positive
query tests the actual result, with alternatives wherever prescribed.

Compound structure, word identities, contextual denotations, number
of referents and register are supplied analyses. They are not inferred
from a spelling. A compound can itself occur as a member of a larger
one. The two members below are the constituents at the node in question.
-/

namespace Panini.Certified.CompoundGender

open Batch
open B028 (Gender Head)

structure Query (α β : Type) where
  site : α
  out : β

def check {α β : Type} [DecidableEq β] (actions : α → List β) (q : Query α β) :=
  decide (q.out ∈ actions q.site)

theorem check_iff {α β : Type} [DecidableEq β] (actions : α → List β) (q : Query α β) :
    check actions q = true ↔ q.out ∈ actions q.site := decide_eq_true_iff

/-! ## Neuter tatpuruṣas

19 supplies the scope of the *neuter* exception series. It does not
make every tatpuruṣa neuter. In particular the unqualified tatpuruṣa
condition used again for apatha in 30 does not carry these exclusions.
A tatpuruṣa other than nañ and karmadhāraya is in scope even when
another classification also applies. Head.other stands for every
remaining last member, of any gender.
-/

inductive Kind where
  | tat (category : B028.TatKind)
  | dvandva | bahuvrihi | avyayibhava | other
  deriving DecidableEq, Repr

def scope : Kind → Bool
  | .tat .ordinary => true
  | _ => false

def regular (k : Kind) : Prop :=
  (∃ t, k = .tat t) ∧ k ≠ .tat .nan ∧ k ≠ .tat .karmadharaya

theorem scope_iff (k : Kind) : scope k = true ↔ regular k := by
  cases k with
  | tat t => cases t <;> simp [scope,regular]
  | _ => simp [scope,regular]

inductive Article where
  | kantha | inception | shadow | patron | gathering | option
  deriving Repr, DecidableEq

def Article.num : Article → Nat
  | .kantha => 20 | .inception => 21 | .shadow => 22
  | .patron => 23 | .gathering => 24 | .option => 25

def inheritances (k : Kind) : List (Nat × Gender) :=
  if scope k then
    [Article.kantha,.inception,.shadow,.patron,.gathering,.option].map
      (fun a => (a.num,.neuter))
  else []

def inheritance (q : Query Kind (Nat × Gender)) : Prop :=
  regular q.site ∧ 20 ≤ q.out.1 ∧ q.out.1 < 26 ∧ q.out.2 = .neuter

-- coverage: 2.4.19 | exactScope | Pass the neuter exception heading to 20 through 25 for tatpuruṣas excluding nañ and karmadhāraya.
-- reading: 2.4.19 | exactScope | Kāśikā adhikāra with two independent exclusions and an inherited gender, ending before the final-member rule | Compound analysis and proposed recipient number in this pāda | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactScope : RuleExact "2.4.19" (check inheritances) inheritance := by
  constructor
  · rintro ⟨k,n,g⟩
    rw [check_iff]
    by_cases h : regular k
    · simp [inheritances,scope_iff,inheritance,h,Article.num]
      by_cases hg : g = .neuter <;> simp [hg] <;> omega
    · simp [inheritances,scope_iff,inheritance,h]
  · exact ⟨⟨.tat .ordinary,22,.neuter⟩,rfl⟩
  · exact ⟨⟨.tat .nan,25,.neuter⟩,rfl⟩

/-- A royal use carries its original citation. Thus the distinction
between rājan and every other word for king is lexical, without a
sample list of synonyms. The conventional amanuṣya class includes
rakṣas, piśāca and their like, and excludes ordinary inanimate things. -/
inductive First where
  | ruler (lemma : String)
  | spirit
  | other
  deriving Repr, DecidableEq

structure Tat where
  kind : Kind
  last : Head
  first : First := .other
  proper : Bool := false
  usinara : Bool := false
  founding : Bool := false
  abundant : Bool := false
  gathering : Bool := false

def exceptionalFirst : First → Bool
  | .ruler name => name != "rājan"
  | .spirit => true
  | .other => false

/-- Generate all grounds on the same input. In the overlap of 23 and
24 both grounds yield neuter. In the overlap of 22 and 25 the
mandatory rule defeats the option. The unmarked branch of 25
retains the lexical gender of its head at this step. -/
def grounds (t : Tat) : List Article :=
  match t.last with
  | .kantha => if t.proper && t.usinara then [.kantha] else []
  | .upajna | .upakrama => if t.founding then [.inception] else []
  | .chaya => if t.abundant then [.shadow] else [.option]
  | .sabha =>
    (if exceptionalFirst t.first then [.patron] else []) ++
    (if t.gathering then [.gathering] else [])
  | h => if B028.admitsOption h then [.option] else []

def tatActions (a : Article) (t : Tat) : List Gender :=
  if scope t.kind && (grounds t).contains a then
    if a == .option then [.neuter,t.last.lexicalGender] else [.neuter]
  else []

def Condition (a : Article) (t : Tat) : Prop :=
  match a with
  | .kantha => t.last = .kantha ∧ t.proper = true ∧ t.usinara = true
  | .inception => (t.last = .upajna ∨ t.last = .upakrama) ∧ t.founding = true
  | .shadow => t.last = .chaya ∧ t.abundant = true
  | .patron => t.last = .sabha ∧
      (t.first = .spirit ∨ ∃ k, t.first = .ruler k ∧ k ≠ "rājan")
  | .gathering => t.last = .sabha ∧ t.gathering = true
  | .option => t.last = .sena ∨ t.last = .sura ∨
      (t.last = .chaya ∧ t.abundant = false) ∨ t.last = .shala ∨ t.last = .nisha

def tatSpec (a : Article) (q : Query Tat Gender) : Prop :=
  regular q.site.kind ∧ Condition a q.site ∧
    (q.out = .neuter ∨ (a = .option ∧ q.out = .fem))

private theorem optional_fem (t : Tat) (h : Condition .option t) :
    t.last.lexicalGender = .fem := by
  change t.last = .sena ∨ t.last = .sura ∨
      (t.last = .chaya ∧ t.abundant = false) ∨ t.last = .shala ∨ t.last = .nisha at h
  rcases h with e | e | ⟨e,_⟩ | e | e <;> rw [e] <;> rfl

private theorem first_iff (f : First) : exceptionalFirst f = true ↔
    f = .spirit ∨ ∃ k, f = .ruler k ∧ k ≠ "rājan" := by
  cases f <;> simp [exceptionalFirst]

private theorem grounds_iff (a : Article) (t : Tat) :
    a ∈ grounds t ↔ Condition a t := by
  cases e : t.last <;> cases a <;>
    simp [grounds,Condition,e,B028.admitsOption,List.mem_ite_nil_right,first_iff] <;>
      split <;> simp_all

theorem tat_exact (a : Article) (q : Query Tat Gender) :
    check (tatActions a) q = true ↔ tatSpec a q := by
  have he : (scope q.site.kind && (grounds q.site).contains a) = true ↔
      regular q.site.kind ∧ Condition a q.site := by
    simp [scope_iff,grounds_iff]
  simp only [check_iff,tatActions,tatSpec,beq_iff_eq]
  by_cases h : regular q.site.kind ∧ Condition a q.site
  · rw [if_pos (he.mpr h)]
    by_cases e : a = .option
    · subst a
      simp [h.1,h.2,optional_fem q.site h.2]
    · simp [h.1,h.2,e]
  · rw [if_neg (mt he.mp h),← and_assoc]
    simp [h]


-- coverage: 2.4.20 | exactKantha | Assign neuter to the eligible kanthā compound when used as a proper name in Uśīnara.
-- reading: 2.4.20 | exactKantha | Kāśikā requires both naming use and location of the kanthā, under 19 | Compound type, lexical head, naming use and geographic analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactKantha : RuleExact "2.4.20" (check (tatActions .kantha)) (tatSpec .kantha) := by
  exact ⟨tat_exact .kantha,
    ⟨⟨{kind := .tat .ordinary,last := .kantha,proper := true,usinara := true},.neuter⟩,rfl⟩,
    ⟨⟨{kind := .tat .ordinary,last := .kantha,proper := true},.neuter⟩,rfl⟩⟩

-- coverage: 2.4.21 | exactOrigin | Assign neuter to eligible upajñā and upakrama compounds in a statement of the original discovery or undertaking.
-- reading: 2.4.21 | exactOrigin | Kāśikā distinguishes announcing the beginning of the thing itself from attributing a particular instance, under 19 | Compound analysis and intent to report the inception of the referent | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactOrigin : RuleExact "2.4.21" (check (tatActions .inception)) (tatSpec .inception) := by
  exact ⟨tat_exact .inception,
    ⟨⟨{kind := .tat .ordinary,last := .upakrama,founding := true},.neuter⟩,rfl⟩,
    ⟨⟨{kind := .tat .ordinary,last := .upajna},.neuter⟩,rfl⟩⟩

-- coverage: 2.4.22 | exactShadow | Numerous shade-producers force neuter in an eligible chāyā compound.
-- reading: 2.4.22 | exactShadow | Kāśikā takes abundance as a property of the prior member and makes the rule mandatory over 25 | Compound analysis and multiplicity of the source of shade | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactShadow : RuleExact "2.4.22" (check (tatActions .shadow)) (tatSpec .shadow) := by
  exact ⟨tat_exact .shadow,
    ⟨⟨{kind := .tat .ordinary,last := .chaya,abundant := true},.neuter⟩,rfl⟩,
    ⟨⟨{kind := .tat .ordinary,last := .chaya,abundant := true},.fem⟩,rfl⟩⟩

-- coverage: 2.4.23 | exactPatron | Make sabhā compounds neuter after a synonym of rājan or a term denoting an amanuṣya in the conventional sense.
-- reading: 2.4.23 | exactPatron | Kāśikā excludes the word rājan itself and mere inanimate objects, under 19 | Compound analysis, lexical identity and ruler or supernatural-being denotation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactPatron : RuleExact "2.4.23" (check (tatActions .patron)) (tatSpec .patron) := by
  exact ⟨tat_exact .patron,
    ⟨⟨{kind := .tat .ordinary,last := .sabha,first := .ruler "ina"},.neuter⟩,rfl⟩,
    ⟨⟨{kind := .tat .ordinary,last := .sabha,first := .ruler "rājan"},.neuter⟩,rfl⟩⟩

-- coverage: 2.4.24 | exactAssembly | When sabhā denotes a gathering, the eligible tatpuruṣa is neuter irrespective of first member.
-- reading: 2.4.24 | exactAssembly | Kāśikā saṅghāta sense independently sufficient under 19 | Compound type, lexical head and whether sabhā denotes the assembled group | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactAssembly : RuleExact "2.4.24" (check (tatActions .gathering)) (tatSpec .gathering) := by
  exact ⟨tat_exact .gathering,
    ⟨⟨{kind := .tat .ordinary,last := .sabha,gathering := true},.neuter⟩,rfl⟩,
    ⟨⟨{kind := .tat .karmadharaya,last := .sabha,gathering := true},.neuter⟩,rfl⟩⟩

-- coverage: 2.4.25 | exactFive | Permit neuter or feminine with senā, surā, chāyā, śālā and niśā, except where 22 requires neuter.
-- reading: 2.4.25 | exactFive | Kāśikā optional neuter under 19, showing lexical gender in the branch declining replacement | Compound structure, head identity and abundance of shade sources | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactFive : RuleExact "2.4.25" (check (tatActions .option)) (tatSpec .option) := by
  exact ⟨tat_exact .option,
    ⟨⟨{kind := .tat .ordinary,last := .chaya},.fem⟩,rfl⟩,
    ⟨⟨{kind := .tat .ordinary,last := .chaya,abundant := true},.fem⟩,rfl⟩⟩


/-! ## First-member agreement and apatha

The cited pairs denote complete compounds. Their two members can
represent more than two individuals. A longer coordination cannot
qualify merely by ending in the same two words. The two first-member
rules apply to an itaretara-dvandva, never to its collective reading.
The B029 residual classes stand for all unrelated first and last
members. The negation key in the apatha test identifies nañ.
-/

open B029 (Register Left Right CoordNumber)

inductive Link where
  | enumerate (number : CoordNumber)
  | collective
  | tat
  | other
  deriving DecidableEq

structure Pair where
  use : Link
  register : Register
  first : Left
  last : Right

inductive PairRule where
  | horse | vedic | road
  deriving DecidableEq

def pairActions (a : PairRule) (p : Pair) : List B029.Gender :=
  match p.use with
  | .enumerate _ =>
    let src := if p.first = .ashva then PairRule.horse else .vedic
    if src = a then (B029.firstAgreement p.register p.first p.last).toList else []
  | .tat =>
    if a = .road ∧ p.first = .negation ∧ p.last = .patha then
      [B029.compoundGender p.register .tatpurusha p.first p.last]
    else []
  | _ => []

def pairSpec (a : PairRule) (q : Query Pair B029.Gender) : Prop :=
  let p := q.site
  let counted := p.use = .enumerate .dual ∨ p.use = .enumerate .plural
  match a with
  | .horse => counted ∧ p.first = .ashva ∧ p.last = .vadava ∧ q.out = .masc
  | .vedic => counted ∧ p.register = .vedic ∧
      ((p.first = .hemanta ∧ p.last = .shishira ∧ q.out = .masc) ∨
       (p.first = .ahan ∧ p.last = .ratra ∧ q.out = .neut))
  | .road => p.use = .tat ∧ p.first = .negation ∧ p.last = .patha ∧ q.out = .neut

theorem pair_exact (a : PairRule) (q : Query Pair B029.Gender) :
    check (pairActions a) q = true ↔ pairSpec a q := by
  rcases q with ⟨⟨k,r,x,y⟩,g⟩
  rw [check_iff]
  cases k with
  | enumerate n =>
    have hn : n = .dual ∨ n = .plural := by cases n <;> simp
    cases a <;> cases x <;>
      simp [pairActions,pairSpec,hn,B029.firstAgreement] <;>
      cases r <;> cases y <;> simp <;> exact eq_comm
  | tat =>
    cases a <;> simp [pairActions,pairSpec]
    by_cases hx : x = .negation <;> by_cases hy : y = .patha <;>
      simp [hx,hy,B029.compoundGender]
  | _ => cases a <;> simp [pairActions,pairSpec]

-- coverage: 2.4.27 | exactHorse | Enumerative aśva plus vaḍavā receives the first member's masculine gender in dual and plural.
-- reading: 2.4.27 | exactHorse | Kāśikā excludes the collective branch of 12 and reads the cited dual as nonrestrictive | Two lexical members of the whole compound, coordination reading and number | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactHorse : RuleExact "2.4.27" (check (pairActions .horse)) (pairSpec .horse) := by
  exact ⟨pair_exact .horse,⟨⟨⟨.enumerate .plural,.ordinary,.ashva,.vadava⟩,.masc⟩,rfl⟩,
    ⟨⟨⟨.collective,.ordinary,.ashva,.vadava⟩,.masc⟩,rfl⟩⟩

-- coverage: 2.4.28 | exactVedic | In chandas hemanta-śiśira is masculine and ahorātra neuter by first-member agreement.
-- reading: 2.4.28 | exactVedic | Kāśikā applies to both enumerative numbers and only to Vedic usage | Compound identities, type, number and register | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactVedic : RuleExact "2.4.28" (check (pairActions .vedic)) (pairSpec .vedic) := by
  exact ⟨pair_exact .vedic,⟨⟨⟨.enumerate .plural,.vedic,.ahan,.ratra⟩,.neut⟩,rfl⟩,
    ⟨⟨⟨.enumerate .dual,.ordinary,.hemanta,.shishira⟩,.masc⟩,rfl⟩⟩

-- coverage: 2.4.30 | exactApatha | Assign neuter to apatha as a tatpuruṣa.
-- reading: 2.4.30 | exactApatha | Kāśikā retains the tatpuruṣa condition and excludes externally agreeing bahuvrīhis | Compound type and the lexical nañ and patha identities | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactApatha : RuleExact "2.4.30" (check (pairActions .road)) (pairSpec .road) := by
  exact ⟨pair_exact .road,⟨⟨⟨.tat,.ordinary,.negation,.patha⟩,.neut⟩,rfl⟩,
    ⟨⟨⟨.other,.ordinary,.negation,.patha⟩,.neut⟩,rfl⟩⟩


/-! ## Anvādeśa

A discourse supplies antecedent predications in the relevant context. Each mention records
the referent (possibly a group) and the assertion or instruction.
Mere pointing which introduces the subject of a single instruction
belongs to that same predication. Thus a repeated word alone will
not suffice. A previous mention need not be the same pronoun.

The proposed output is the *whole* replacement after marker deletion
and its accent instructions. In particular no akac survives in aś.
The current base key is its original identity, including idam with
akac. None means a different lexical item or affix. The case marks
denote original sup identities. This step precedes gender-specific
inflection. For neuter accusative singular we follow the analysis
of the supplementary enad as ad for am following ena, see
Laghu-Pāṇinīyam §363,
https://sa.wikisource.org/wiki/पृष्ठम्:Laghu_paniniyam_vol1.djvu/१४७ .
That separate change to the ending is not part of the stem replacement.
-/

open B029 (Pronoun Mention Ending Change)

structure Discourse where
  earlier : List Mention
  current : Mention
  pronoun : Option Pronoun
  ending : Option Ending

inductive Renewal where
  | stem | both | ena
  deriving DecidableEq

def selectChange : Renewal → Change
  | .stem => ⟨"a",.anudatta,.unchanged⟩
  | .both => ⟨"a",.anudatta,.anudatta⟩
  | .ena => ⟨"ena",.anudatta,.unchanged⟩

def repeatRun (r : Renewal) (q : Query Discourse Change) : Bool :=
  let d := q.site
  match d.pronoun,d.ending with
  | some p,some e =>
    d.earlier.any fun a =>
      B029.anaphora (some a) d.current p e == some (selectChange r) &&
        q.out == selectChange r
  | _,_ => false

def renewed (d : Discourse) : Prop :=
  ∃ a ∈ d.earlier, a.refId = d.current.refId ∧ a.predId ≠ d.current.predId

def domain : Renewal → Pronoun → Ending → Prop
  | .both,p,e => p = .etad ∧ (e = .tra ∨ e = .tas)
  | .stem,p,.sup c n => p = .idam ∧
    ((c = .ins ∧ n ≠ .sg) ∨ c = .dat ∨ c = .abl ∨
      ((c = .gen ∨ c = .loc) ∧ n ≠ .du))
  | .ena,_,.sup c n =>
    c = .acc ∨ (c = .ins ∧ n = .sg) ∨ ((c = .gen ∨ c = .loc) ∧ n = .du)
  | _,_,_ => False

def repeatSpec (r : Renewal) (q : Query Discourse Change) : Prop :=
  renewed q.site ∧
    (∃ p e, q.site.pronoun = some p ∧ q.site.ending = some e ∧ domain r p e) ∧
    q.out.base = (if r = .ena then "ena" else "a") ∧ q.out.stemAccent = .anudatta ∧
    q.out.suffixAccent = (if r = .both then .anudatta else .unchanged)

private theorem change_iff (r : Renewal) (p : Pronoun) (e : Ending) :
    B029.repeatPlan p e = some (selectChange r) ↔ domain r p e := by
  cases e with
  | sup c n =>
    cases r <;> cases p <;> cases c <;> cases n <;>
      simp only [domain,selectChange] <;> decide
  | _ => cases r <;> cases p <;> simp only [domain,selectChange] <;> decide

theorem repetition_exact (r : Renewal) (q : Query Discourse Change) :
    repeatRun r q = true ↔ repeatSpec r q := by
  rcases q with ⟨⟨past,now,p,e⟩,⟨base,stem,suffix⟩⟩
  cases p <;> cases e <;>
    simp [repeatRun,repeatSpec,renewed,List.any_eq_true,B029.repeatConditions,
      change_iff,← and_assoc,exists_and_right]
  cases r <;> simp [selectChange,and_assoc]

-- coverage: 2.4.32 | exactIdam | In renewed reference replace idam by low aś from the instrumental onward outside ṭā and os.
-- reading: 2.4.32 | exactIdam | Kāśikā whole replacement even with akac, preempted in the specified slots by 34 | Referent and predication identities, original pronoun and following affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactIdam : RuleExact "2.4.32" (repeatRun .stem) (repeatSpec .stem) := by
  exact ⟨repetition_exact .stem,
    ⟨⟨⟨[⟨3,1⟩],⟨3,2⟩,some .idam,some (.sup .dat .sg)⟩,⟨"a",.anudatta,.unchanged⟩⟩,rfl⟩,
    ⟨⟨⟨[⟨3,1⟩],⟨3,2⟩,some .idam,some (.sup .ins .sg)⟩,⟨"a",.anudatta,.unchanged⟩⟩,rfl⟩⟩

-- coverage: 2.4.33 | exactEtad | In renewed reference replace etad by aś and assign anudātta both to it and to following tra or tas.
-- reading: 2.4.33 | exactEtad | Kāśikā requires the two low accents and the separate predication context | Referent and predication identities, pronoun and suffix identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactEtad : RuleExact "2.4.33" (repeatRun .both) (repeatSpec .both) := by
  exact ⟨repetition_exact .both,
    ⟨⟨⟨[⟨3,1⟩],⟨3,2⟩,some .etad,some .tas⟩,⟨"a",.anudatta,.anudatta⟩⟩,rfl⟩,
    ⟨⟨⟨[⟨3,1⟩],⟨3,2⟩,some .etad,some .tas⟩,⟨"a",.anudatta,.unchanged⟩⟩,rfl⟩⟩

-- coverage: 2.4.34 | exactEna | In renewed reference both demonstratives take low ena in the accusatives and before ṭā or either os.
-- reading: 2.4.34 | exactEna | Kāśikā carries both idam and etad, local stem step before gender-specific inflection including the separate neuter ad analysis | Referent and predication identities, current pronoun and sup identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactEna : RuleExact "2.4.34" (repeatRun .ena) (repeatSpec .ena) := by
  exact ⟨repetition_exact .ena,
    ⟨⟨⟨[⟨3,1⟩],⟨3,2⟩,some .etad,some (.sup .loc .du)⟩,⟨"ena",.anudatta,.unchanged⟩⟩,rfl⟩,
    ⟨⟨⟨[⟨3,1⟩],⟨3,1⟩,some .idam,some (.sup .acc .sg)⟩,⟨"ena",.anudatta,.unchanged⟩⟩,rfl⟩⟩


/-! ## The ārdhadhātuka heading and the replacements it governs

The *intended* environment is supplied by prior analysis, including
any applicable Vedic classification. That is why luṅ is represented
directly even when an intervening affix will be introduced later.
An affix already visible does not by itself establish this environment.
The pinned adhikāra fields run up to and including 57, in agreement
with the Kāśikā's boundary at 58.

For the individual actions below the trigger keys mean actual affix
identities, never mere substrings. The residual keys cover all other
triggers and roots. Outputs use technical citations, with the ḷ of
ghasḷ preserved as a marker and no merely articulatory i on vay.
No subsequent grade, reduplication or final-a loss is included.
-/

inductive Field where
  | ardha | sarva | none
  deriving Repr, DecidableEq

def downstream (f : Field) : List Nat :=
  if f == .ardha then (List.range 22).map (36 + ·) else []

def governed (q : Query Field Nat) : Prop :=
  q.site = .ardha ∧ 35 < q.out ∧ q.out < 58

-- coverage: 2.4.35 | exactField | Pass the ārdhadhātuka requirement to precisely the instructions following 35 through 57.
-- reading: 2.4.35 | exactField | Kāśikā viṣayasaptamī, conditioning the operation by intended domain without requiring an overt suffix | Intended affix class and recipient sūtra number in this pāda | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactField : RuleExact "2.4.35" (check downstream) governed := by
  constructor
  · rintro ⟨f,n⟩
    rw [check_iff]
    cases f <;> simp [downstream,governed]
    constructor
    · rintro ⟨m,h,rfl⟩; omega
    · intro h
      exact ⟨n-36,by omega,by omega⟩
  · exact ⟨⟨.ardha,42⟩,rfl⟩
  · exact ⟨⟨.ardha,58⟩,rfl⟩

inductive Source where
  | eat | weave | strike | other
  deriving Repr, DecidableEq

inductive Cue where
  | lung | san | ghan | ap | lit | ling | other
  deriving Repr, DecidableEq

structure Plan where
  source : Source
  cue : Cue
  field : Field
  pada : B029.Pada

inductive Operation where
  | aorist | noun | perfect | weave | optative | strike
  deriving DecidableEq

def Operation.number : Operation → Nat
  | .aorist => 37 | .noun => 38 | .perfect => 40
  | .weave => 41 | .optative => 42 | .strike => 43

/-- Dispatch by the intended following element, including the distinct
middle option of 44, which applies only to the aorist. -/
def changes (s : Source) (c : Cue) (p : B029.Pada) : Option (Operation × List String) :=
  match c with
  | .lung =>
    match s with
    | .eat => some (.aorist,["ghasḷ"])
    | .strike => some (.strike,if p = .atmane then ["han","vadha"] else ["vadha"])
    | _ => none
  | .ling => if s = .strike then some (.optative,["vadha"]) else none
  | .lit =>
    match s with
    | .eat => some (.perfect,["ad","ghasḷ"])
    | .weave => some (.weave,["veñ","vay"])
    | _ => none
  | .san => if s = .eat then some (.aorist,["ghasḷ"]) else none
  | .ghan | .ap => if s = .eat then some (.noun,["ghasḷ"]) else none
  | .other => none

def actions (a : Operation) (s : Source) (c : Cue) (p : B029.Pada) : List String :=
  match changes s c p with
  | some (key,bases) => if key = a then bases else []
  | none => []

def rootActions (a : Operation) (b : Plan) : List String :=
  if a.number ∈ downstream b.field then actions a b.source b.cue b.pada else []

def prescription (a : Operation) (s : Source) (c : Cue) (p : B029.Pada) (w : String) : Prop :=
  match a with
  | .aorist => s = .eat ∧ (c = .lung ∨ c = .san) ∧ w = "ghasḷ"
  | .noun => s = .eat ∧ (c = .ghan ∨ c = .ap) ∧ w = "ghasḷ"
  | .perfect => s = .eat ∧ c = .lit ∧ (w = "ad" ∨ w = "ghasḷ")
  | .weave => s = .weave ∧ c = .lit ∧ (w = "veñ" ∨ w = "vay")
  | .optative => s = .strike ∧ c = .ling ∧ w = "vadha"
  | .strike => s = .strike ∧ c = .lung ∧ ((p = .atmane ∧ w = "han") ∨ w = "vadha")

def rootSpec (a : Operation) (q : Query Plan String) : Prop :=
  q.site.field = .ardha ∧ prescription a q.site.source q.site.cue q.site.pada q.out

private theorem local_forms (a : Operation) (s : Source) (c : Cue) (p : B029.Pada) (w : String) :
    w ∈ actions a s c p ↔ prescription a s c p w := by
  cases a <;> cases s <;> cases c <;>
    simp [prescription] <;> first
    | exact List.mem_singleton
    | exact List.not_mem_nil
    | exact List.mem_cons.trans (or_congr Iff.rfl List.mem_singleton)
    | cases p <;> simp [actions,changes]

theorem root_exact (a : Operation) (q : Query Plan String) :
    check (rootActions a) q = true ↔ rootSpec a q := by
  have hf : a.number ∈ downstream q.site.field ↔ q.site.field = .ardha := by
    have hi : 35 < a.number ∧ a.number < 58 := by cases a <;> decide
    have hh := exactField.iff_spec ⟨q.site.field,a.number⟩
    simpa [check_iff,governed,hi.1,hi.2] using hh
  rw [check_iff,rootActions,rootSpec]
  by_cases h : q.site.field = .ardha
  · rw [if_pos (hf.mpr h),local_forms]
    simp [h]
  · rw [if_neg (mt hf.mp h)]
    simp [h]


-- coverage: 2.4.37 | exactAd | Replace ad by marked ghasḷ in the luṅ or san environment.
-- reading: 2.4.37 | exactAd | Kāśikā carries ad and the intended ārdhadhātuka context, retaining the ḷ marker for aṅ | Root identity, intended affix and field, before reduplication | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactAd : RuleExact "2.4.37" (check (rootActions .aorist)) (rootSpec .aorist) := by
  exact ⟨root_exact .aorist,⟨⟨⟨.eat,.san,.ardha,.parasmai⟩,"ghasḷ"⟩,rfl⟩,
    ⟨⟨⟨.eat,.lung,.ardha,.atmane⟩,"ad"⟩,rfl⟩⟩

-- coverage: 2.4.38 | exactGhanAp | Extend the marked ghasḷ substitution for ad to ghañ and ap.
-- reading: 2.4.38 | exactGhanAp | Kāśikā carries the root and replacement of 37 under 35 | Independently licensed suffix and root, intended class | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactGhanAp : RuleExact "2.4.38" (check (rootActions .noun)) (rootSpec .noun) := by
  exact ⟨root_exact .noun,⟨⟨⟨.eat,.ap,.ardha,.parasmai⟩,"ghasḷ"⟩,rfl⟩,
    ⟨⟨⟨.eat,.ghan,.ardha,.parasmai⟩,"ad"⟩,rfl⟩⟩

-- coverage: 2.4.40 | exactPerfectAd | Liṭ admits either unchanged ad or its marked substitute ghasḷ.
-- reading: 2.4.40 | exactPerfectAd | Kāśikā alternative before the perfect, independent of the Vedic bahulam extension | Root identity, intended lakāra and field | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactPerfectAd : RuleExact "2.4.40" (check (rootActions .perfect)) (rootSpec .perfect) := by
  exact ⟨root_exact .perfect,⟨⟨⟨.eat,.lit,.ardha,.parasmai⟩,"ad"⟩,rfl⟩,
    ⟨⟨⟨.eat,.san,.ardha,.parasmai⟩,"ad"⟩,rfl⟩⟩

-- coverage: 2.4.41 | exactWeave | Liṭ admits the original veñ and the substitute vay.
-- reading: 2.4.41 | exactWeave | Kāśikā inherits the choice and liṭ and treats i in vayi as articulatory | Root identity, intended lakāra and field before subsequent saṃprasāraṇa | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactWeave : RuleExact "2.4.41" (check (rootActions .weave)) (rootSpec .weave) := by
  exact ⟨root_exact .weave,⟨⟨⟨.weave,.lit,.ardha,.parasmai⟩,"vay"⟩,rfl⟩,
    ⟨⟨⟨.weave,.lit,.ardha,.parasmai⟩,"vayi"⟩,rfl⟩⟩

-- coverage: 2.4.42 | exactHanLing | Replace han by a-final vadha in ārdhadhātuka liṅ of either pada.
-- reading: 2.4.42 | exactHanLing | Kāśikā uses the intended class to distinguish ordinary potential from benediction and excludes the aorist option | Root, intended lakāra, pada and affix class supplied upstream | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactHanLing : RuleExact "2.4.42" (check (rootActions .optative)) (rootSpec .optative) := by
  exact ⟨root_exact .optative,⟨⟨⟨.strike,.ling,.ardha,.atmane⟩,"vadha"⟩,rfl⟩,
    ⟨⟨⟨.strike,.ling,.sarva,.atmane⟩,"vadha"⟩,rfl⟩⟩

-- coverage: 2.4.43 | exactHanLung | Extend vadha for han to luṅ, retaining han as a second choice only in the middle under 44.
-- reading: 2.4.43 | exactHanLung | Kāśikā joint reading with the immediately following ātmanepada exception | Root, intended lakāra, pada and field before final a loss | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactHanLung : RuleExact "2.4.43" (check (rootActions .strike)) (rootSpec .strike) := by
  exact ⟨root_exact .strike,⟨⟨⟨.strike,.lung,.ardha,.atmane⟩,"han"⟩,rfl⟩,
    ⟨⟨⟨.strike,.lung,.ardha,.parasmai⟩,"han"⟩,rfl⟩⟩


/-! ## Counting collectives

In 1 the singularity is that of the group. A second group does not
double the count of every item for agreement. We work on a list of
occurrences of one analysed formation, each carrying its constituents
as identifiers. An empty list makes no agreement claim. The execution
counts one for each whole, whereas the specification uses the shape
of the collection and ignores internal cardinality.
-/

inductive DviguSense where
  | aggregate | derivative | furtherMember
  deriving DecidableEq

inductive Grouping where
  | dvigu (sense : DviguSense)
  | elsewhere
  deriving DecidableEq

structure Groups where
  formation : Grouping
  members : List (List Nat)

def units : List (List Nat) → Nat
  | [] => 0
  | _ :: gs => units gs + 1

def groupActions (q : Groups) : List B028.Number :=
  if q.formation = .dvigu .aggregate then
    match units q.members with
    | 0 => []
    | 1 => [.singular]
    | 2 => [.dual]
    | _ => [.plural]
  else []

def groupSpec (q : Query Groups B028.Number) : Prop :=
  q.site.formation = .dvigu .aggregate ∧
  match q.site.members with
  | [] => False
  | [_] => q.out = .singular
  | [_,_] => q.out = .dual
  | _ => q.out = .plural

-- coverage: 2.4.1 | exactDvigu | Each collective dvigu counts as one unit for agreement, independently of its internal cardinality.
-- reading: 2.4.1 | exactDvigu | Kāśikā samāhāra-dvigu only, with singularity of sense also controlling agreement | Formation analysis, collective sense and the occurrences with their constituents | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactDvigu : RuleExact "2.4.1" (check groupActions) groupSpec := by
  constructor
  · rintro ⟨⟨k,xs⟩,n⟩
    rw [check_iff]
    by_cases hk : k = .dvigu .aggregate
    · match xs with
      | [] | [_] | [_,_] | _ :: _ :: _ :: _ => simp [groupSpec,groupActions,hk,units]
    · simp [groupSpec,groupActions,hk]
  · exact ⟨⟨⟨.dvigu .aggregate,[[1,2,3,4,5]]⟩,.singular⟩,rfl⟩
  · exact ⟨⟨⟨.dvigu .derivative,[[1,2,3,4,5]]⟩,.singular⟩,rfl⟩

/-! ## Dvandva clauses on arbitrary lists of members

An event at this stage specifies samāhāra, itaretarayoga or both.
As explicitly stated under 2, these are the domain restrictions on
the two constructions. They precede a separate count expressed about
the constituents under 15–16. The entire list is analysed in its
current use. Semantic descriptions can overlap, e.g. a student name
can also designate adherents of a Vedic school. The fields below are
independent. In 5 proximity pertains to study (text or practice,
Nyāsa ad 5). Kinship alone fails this test. In 10
both fields refer strictly to vocabulary in the historical commentary.
They do not classify people or endorse a social practice.
-/

inductive Place where
  | river | janapada | village | city | other
  deriving DecidableEq

inductive Vessel where
  | restored | excluded | other
  deriving DecidableEq

structure Entry where
  gender : Gender := .masc
  school : Bool := false
  soma : Bool := false
  yajur : Bool := false
  namedByStudy : Bool := false
  place : Place := .other
  shudraTerm : Bool := false
  vessel : Vessel := .other
  substance : Bool := false

inductive Relation where
  | hostility | contraries | unrelated
  deriving DecidableEq

structure Series where
  kind : Kind
  left : Entry
  right : Entry
  rest : List Entry := []
  known : Bool := false
  verb : String := ""
  aorist : Bool := false
  textClose : Bool := false
  practiceClose : Bool := false
  relation : Relation := .unrelated
  permanent : Bool := false

def Series.words (s : Series) := s.left :: s.right :: s.rest

inductive Topic where
  | schools | sacrifices | study | geography | hostility | historical | contrary
  deriving DecidableEq

def filterTopic (a : Topic) (s : Series) : Bool :=
  let xs := s.words
  match a with
  | .schools => xs.all Entry.school && s.known && s.aorist && ["sthā","iṇ"].contains s.verb
  | .sacrifices => xs.all (fun e => e.soma && e.yajur && e.gender != .neuter)
  | .study => (s.textClose || s.practiceClose) && xs.all Entry.namedByStudy
  | .geography =>
    (xs.all (fun e => e.place == .river) || xs.all (fun e => e.place == .janapada)) &&
      xs.any (fun e => e.gender != s.left.gender)
  | .hostility => s.permanent && s.relation == .hostility
  | .historical => xs.all (fun e => e.shudraTerm && e.vessel == .restored)
  | .contrary => s.relation == .contraries && !xs.any Entry.substance

def applicability (a : Topic) (s : Series) : Prop :=
  match a with
  | .schools => (∀ x ∈ s.words, x.school = true) ∧
      (s.verb = "sthā" ∨ s.verb = "iṇ") ∧ s.aorist = true ∧ s.known = true
  | .sacrifices => (∀ x ∈ s.words, x.soma = true ∧ x.yajur = true) ∧
      ¬ ∃ x ∈ s.words, x.gender = .neuter
  | .study => (∀ x ∈ s.words, x.namedByStudy = true) ∧
      (s.practiceClose = true ∨ s.textClose = true)
  | .geography =>
      (∃ k, (k = Place.river ∨ k = .janapada) ∧ ∀ x ∈ s.words, x.place = k) ∧
      ∃ x ∈ s.words, ∃ y ∈ s.words, x.gender ≠ y.gender
  | .hostility => s.relation = .hostility ∧ s.permanent = true
  | .historical => (∀ x ∈ s.words, x.shudraTerm = true) ∧
      (∀ x ∈ s.words, x.vessel = .restored)
  | .contrary => s.relation = .contraries ∧ ∀ x ∈ s.words, x.substance = false

private theorem variation (s : Series) :
    (∃ e ∈ s.words, e.gender ≠ s.left.gender) ↔
      ∃ x ∈ s.words, ∃ y ∈ s.words, x.gender ≠ y.gender := by
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨x,hx,s.left,by simp [Series.words],h⟩
  · rintro ⟨x,hx,y,hy,h⟩
    by_cases e : x.gender = s.left.gender
    · exact ⟨y,hy,fun f => h (e.trans f.symm)⟩
    · exact ⟨x,hx,e⟩

private theorem topic_iff (a : Topic) (s : Series) :
    filterTopic a s = true ↔ applicability a s := by
  cases a <;>
    simp [filterTopic,applicability,List.all_eq_true,List.any_eq_true,variation,
      forall_and,or_and_right,exists_or,and_assoc] <;>
    simp [and_assoc,and_left_comm,and_comm,or_comm,and_or_left,or_and_right]

def policy : Topic → B028.Policy
  | .contrary => .optional
  | _ => .required

def numberActions (a : Topic) (s : Series) : List B028.Reading :=
  if s.kind == .dvandva && filterTopic a s then (policy a).readings else []

def numberSpec (a : Topic) (q : Query Series B028.Reading) : Prop :=
  q.site.kind = .dvandva ∧ applicability a q.site ∧
    (q.out = .collective ∨ (a = .contrary ∧ q.out = .coordinate))

theorem number_exact (a : Topic) (q : Query Series B028.Reading) :
    check (numberActions a) q = true ↔ numberSpec a q := by
  have he : (q.site.kind == .dvandva && filterTopic a q.site) = true ↔
      q.site.kind = .dvandva ∧ applicability a q.site := by simp [topic_iff]
  rw [check_iff,numberActions,numberSpec,← and_assoc,← he]
  split
  · rename_i h
    cases a <;> simp [h,policy,B028.Policy.readings]
  · rename_i h
    simp [h]


/-- The caraṇa field (school) means persons named for a Vedic branch.
Known means that the fact stated was already established from another
source. The verbal keys are root identities. The aorist restriction
is the supplementary sthā/iṇ condition accepted in the commentary. -/
def schoolExample : Series :=
  {kind := .dvandva, left := {school := true}, right := {school := true},
    known := true, verb := "iṇ", aorist := true}

-- coverage: 2.4.3 | exactSchools | A dvandva of branch adherents must receive the collective reading in a restatement with luṅ of sthā or iṇ.
-- reading: 2.4.3 | exactSchools | Kāśikā includes the supplementary verbal restriction, excluding a first assertion | Member denotations, prior knowledge of the fact, verbal root and aorist analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactSchools : RuleExact "2.4.3" (check (numberActions .schools)) (numberSpec .schools) := by
  exact ⟨number_exact .schools,⟨⟨schoolExample,.collective⟩,rfl⟩,
    ⟨⟨{schoolExample with known := false},.collective⟩,rfl⟩⟩

def riteExample : Entry := {soma := true,yajur := true}

-- coverage: 2.4.4 | exactRites | Require collective coordination for nonneuter names of Soma rites prescribed in the Adhvaryu Veda.
-- reading: 2.4.4 | exactRites | Kāśikā restricts kratu to Soma rites and tests the designation of each member | Member genders, ritual class and prescription in the Yajurveda | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactRites : RuleExact "2.4.4" (check (numberActions .sacrifices)) (numberSpec .sacrifices) := by
  exact ⟨number_exact .sacrifices,
    ⟨⟨{kind := .dvandva,left := riteExample,right := riteExample},.collective⟩,rfl⟩,
    ⟨⟨{kind := .dvandva,left := riteExample,right := {riteExample with gender := .neuter}},
      .collective⟩,rfl⟩⟩

def studyExample : Series :=
  {kind := .dvandva,left := {namedByStudy := true},right := {namedByStudy := true},
    practiceClose := true}

-- coverage: 2.4.5 | exactStudy | Require a collective dvandva for designations connected by closely related study.
-- reading: 2.4.5 | exactStudy | Kāśikā with Nyāsa on proximity in the recitation or text, excluding mere study without proximity | Word origins and the contextual relations of the studies, independently of compound type | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactStudy : RuleExact "2.4.5" (check (numberActions .study)) (numberSpec .study) := by
  exact ⟨number_exact .study,⟨⟨studyExample,.collective⟩,rfl⟩,
    ⟨⟨{studyExample with practiceClose := false},.collective⟩,rfl⟩⟩

/-- Follow the exclusion of cities in the Puṣpā Kāśikā text. The
alternative interpretation that includes cities is not used here.
Different genders means a nonuniform gender inventory. -/
def rivers : Series :=
  {kind := .dvandva,left := {place := .river,gender := .fem},right := {place := .river}}

-- coverage: 2.4.7 | exactPlaces | A mixed-gender dvandva of rivers or of territories receives the collective reading, excluding villages and cities.
-- reading: 2.4.7 | exactPlaces | Kāśikā Puṣpā reading of deśa as janapada, with the city exclusion and no mixed town and village case | Classified referents and gender of each member | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactPlaces : RuleExact "2.4.7" (check (numberActions .geography)) (numberSpec .geography) := by
  exact ⟨number_exact .geography,⟨⟨rivers,.collective⟩,rfl⟩,
    ⟨⟨{rivers with rest := [{place := .village}]},.collective⟩,rfl⟩⟩

def hostile : Series :=
  {kind := .dvandva,left := {},right := {},relation := .hostility,permanent := true}

-- coverage: 2.4.9 | exactHostility | Require collective coordination for terms whose referents are enduring enemies, also among animals or birds.
-- reading: 2.4.9 | exactHostility | Kāśikā distinguishes temporary quarrels and gives the mandatory reading precedence over 12 | Semantic relationship between the referents and its duration | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactHostility : RuleExact "2.4.9" (check (numberActions .hostility)) (numberSpec .hostility) := by
  exact ⟨number_exact .hostility,⟨⟨hostile,.collective⟩,rfl⟩,
    ⟨⟨{hostile with permanent := false},.collective⟩,rfl⟩⟩

/-- The lexical class is that called śūdra in this historical source.
Restored and excluded distinguish whether a vessel can be purified
again in the text's account of the custom. No modern classification
of vocations, populations or individuals is supplied. -/
def citedUse : Entry := {shudraTerm := true,vessel := .restored}

-- coverage: 2.4.10 | exactHistorical | Require the collective reading for a dvandva entirely of the historical aniravasita śūdra terms.
-- reading: 2.4.10 | exactHistorical | Kāśikā takes exclusion relative to the ritual vessel, testing every member | Historical lexical usage and treatment of vessels in the cited analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactHistorical : RuleExact "2.4.10" (check (numberActions .historical)) (numberSpec .historical) := by
  exact ⟨number_exact .historical,
    ⟨⟨{kind := .dvandva,left := citedUse,right := citedUse},.collective⟩,rfl⟩,
    ⟨⟨{kind := .dvandva,left := citedUse,right := {citedUse with vessel := .excluded}},
      .collective⟩,rfl⟩⟩

def opposed : Series :=
  {kind := .dvandva,left := {},right := {},relation := .contraries}

-- coverage: 2.4.13 | exactContraries | Permit collective and enumerative readings for opposed abstractions, excluding words denoting concrete bearers.
-- reading: 2.4.13 | exactContraries | Kāśikā carries optionality by ca, before the listed exclusions of 14 and quantity rules | Semantic incompatibility and whether each word denotes a substance in this occurrence | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactContraries : RuleExact "2.4.13" (check (numberActions .contrary)) (numberSpec .contrary) := by
  exact ⟨number_exact .contrary,⟨⟨opposed,.coordinate⟩,rfl⟩,
    ⟨⟨{opposed with left := {substance := true}},.collective⟩,rfl⟩⟩


/-! ## Fixed recitations

The lexical keys below are IAST of the listed junctions, without
the external inflection. They distinguish unlisted phonetic variants
and order. In particular go 'śva is a different key from gavāśva,
and idhmābarhis retains the exceptional length. A key does not tell
us whether this is a dvandva or how many individuals are denoted.

For the prohibition in 14 we follow the Nyāsa on sarpirmadhunī and
madhusarpiṣī. The specifically recited dual is significant for the
semantic ban on grouping. An order prescription elsewhere can still
apply to a plural. The lexical inventory here follows the Puṣpā text.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.14.htm
-/

def gavashva : List String :=
  ["gavāśva","gavāvika","gavaiḍaka","ajāvika","ajaiḍaka","kubjavāmana",
   "kubjakairātaka","putrapautra","śvacaṇḍāla","strīkumāra","dāsīmāṇavaka",
   "śāṭīpicchaka","uṣṭrakhara","uṣṭraśaśa","mūtraśakṛt","mūtrapurīṣa",
   "yakṛnmedas","māṃsaśoṇita","darbhaśara","darbhapūtīka","arjunaśirīṣa",
   "tṛṇolapa","dāsīdāsa","kuṭīkuṭa","bhāgavatībhāgavata"]

def dadhipayas : List String :=
  ["dadhipayas","sarpirmadhu","madhusarpis","brahmaprajāpati","śivavaiśravaṇa",
   "skandaviśākha","parivrāṭkauśika","pravargyopasad","śuklakṛṣṇa",
   "idhmābarhis","dīkṣātapas","śraddhātapas","medhātapas","adhyayanatapas",
   "ulūkhalamusala","ādyāvasāna","śraddhāmedhā","ṛksāman","vāṅmanas"]

structure Citation where
  kind : Kind
  stem : String
  referents : CoordNumber

inductive Recited where
  | fixed | separate

def citedActions (r : Recited) (s : Citation) : List B028.Reading :=
  if s.kind != .dvandva then [] else
    match r with
    | .fixed => if gavashva.contains s.stem then B028.Policy.required.readings else []
    | .separate => if s.referents == .dual && dadhipayas.contains s.stem then
        B028.Policy.forbidden.readings else []

def fixedSpec (q : Query Citation B028.Reading) : Prop :=
  q.site.kind = .dvandva ∧
    (∃ left right, gavashva = left ++ q.site.stem :: right) ∧ q.out = .collective

def separateSpec (q : Query Citation B028.Reading) : Prop :=
  q.site.kind = .dvandva ∧ q.site.referents ≠ .plural ∧
    (∃ left right, dadhipayas = left ++ q.site.stem :: right) ∧ q.out = .coordinate

-- coverage: 2.4.11 | exactGavashva | Require collective coordination for precisely the 25 recited gavāśva-series keys in the Puṣpā text.
-- reading: 2.4.11 | exactGavashva | Kāśikā yathoccāritam retains the actual junction, excluding alternative go ’śva | Compound classification and lexical identity with the junction preserved | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactGavashva : RuleExact "2.4.11" (check (citedActions .fixed)) fixedSpec := by
  constructor
  · intro q
    rw [check_iff,fixedSpec,← List.mem_iff_append]
    by_cases h : q.site.kind = .dvandva <;>
      by_cases e : q.site.stem ∈ gavashva <;>
      simp [citedActions,h,e,B028.Policy.readings]
  · exact ⟨⟨⟨.dvandva,"gavāśva",.dual⟩,.collective⟩,rfl⟩
  · exact ⟨⟨⟨.dvandva,"go'śva",.dual⟩,.collective⟩,rfl⟩

-- coverage: 2.4.14 | exactDadhipayas | Bar collective coordination for the 19 listed dual combinations of the dadhipayas series.
-- reading: 2.4.14 | exactDadhipayas | Kāśikā inventory with the Nyāsa reading of number in the semantic prohibition | Compound classification, joined citation and number of referents | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactDadhipayas : RuleExact "2.4.14" (check (citedActions .separate)) separateSpec := by
  constructor
  · intro q
    rw [check_iff,separateSpec,← List.mem_iff_append]
    cases h : q.site.referents <;>
      by_cases k : q.site.kind = .dvandva <;>
      by_cases e : q.site.stem ∈ dadhipayas <;>
      simp [citedActions,h,k,e,B028.Policy.readings]
  · exact ⟨⟨⟨.dvandva,"dadhipayas",.dual⟩,.coordinate⟩,rfl⟩
  · exact ⟨⟨⟨.dvandva,"sarpirmadhu",.dual⟩,.collective⟩,rfl⟩


/-! ## An overt qualification of the member referents

The input is the actual set of readings entering the operation. A
prohibition here targets an otherwise available collective. The
approximation allows the collective to survive and authorizes the
enumerative alternative. The measure is of the member referents. It remains distinct from the
numeral inside a dvigu. Nearness qualifies a measure. Spatial proximity alone is insufficient. These operations concern the dvandva
itself. No inflection or formation of its external modifier is assumed.
-/

inductive Measurement where
  | absent
  | exactAmount (value : Nat)
  | near (value : Nat)
  | other

structure Counted where
  kind : Kind
  readings : List B028.Reading
  count : Measurement

inductive CountRule where
  | exactAmount | near

def countActions (r : CountRule) (c : Counted) : List B028.Reading :=
  if c.kind == .dvandva && c.readings.contains .collective then
    match r,c.count with
    | .exactAmount,.exactAmount _ => B028.Policy.forbidden.readings
    | .near,.near _ => B028.Policy.optional.readings
    | _,_ => []
  else []

def countSpec (r : CountRule) (q : Query Counted B028.Reading) : Prop :=
  q.site.kind = .dvandva ∧
  (∃ l r, q.site.readings = l ++ .collective :: r) ∧
  match r with
  | .exactAmount => (∃ n, q.site.count = .exactAmount n) ∧ q.out = .coordinate
  | .near => (∃ n, q.site.count = .near n) ∧ (q.out = .collective ∨ q.out = .coordinate)

theorem count_exact (r : CountRule) (q : Query Counted B028.Reading) :
    check (countActions r) q = true ↔ countSpec r q := by
  rw [check_iff,countActions.eq_def,countSpec.eq_def,← List.mem_iff_append,← and_assoc]
  by_cases h : q.site.kind = .dvandva ∧ .collective ∈ q.site.readings
  · cases r <;> cases q.site.count <;> simp [h.1,h.2,B028.Policy.readings]
  · simp [h]

def fromSeries (a : Topic) (s : Series) (n : Measurement) : Counted :=
  ⟨s.kind,numberActions a s,n⟩

-- coverage: 2.4.15 | exactCount | Stating an exact measure of the member referents removes the collective reading and keeps enumerative coordination.
-- reading: 2.4.15 | exactCount | Kāśikā carries the prohibition for a dvandva otherwise admitting unit treatment | Actual incoming readings and an external quantity expressed about the constituent meanings | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactCount : RuleExact "2.4.15" (check (countActions .exactAmount)) (countSpec .exactAmount) := by
  exact ⟨count_exact .exactAmount,
    ⟨⟨fromSeries .schools schoolExample (.exactAmount 10),.coordinate⟩,rfl⟩,
    ⟨⟨fromSeries .schools schoolExample (.exactAmount 10),.collective⟩,rfl⟩⟩

-- coverage: 2.4.16 | exactApproximate | With a quantity expressed approximately allow both collective and enumerative coordination of the member referents.
-- reading: 2.4.16 | exactApproximate | Kāśikā takes proximity relative to 15 and gives both branches for the dvandva itself | Incoming readings before the count qualification and approximate quantity of the constituents | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactApproximate : RuleExact "2.4.16" (check (countActions .near)) (countSpec .near) := by
  exact ⟨count_exact .near,
    ⟨⟨fromSeries .schools schoolExample (.near 10),.collective⟩,rfl⟩,
    ⟨⟨fromSeries .schools schoolExample (.exactAmount 10),.collective⟩,rfl⟩⟩

theorem choices_after_count (a : Topic) (s : Series) (n : Nat)
    (hd : s.kind = .dvandva) (hk : applicability a s) :
    countActions .exactAmount (fromSeries a s (.exactAmount n)) = [.coordinate] ∧
    countActions .near (fromSeries a s (.near n)) = [.collective,.coordinate] := by
  have hc : filterTopic a s = true := (topic_iff a s).mpr hk
  cases a <;>
    simp [countActions,fromSeries,numberActions,hd,hc,B028.Policy.readings,policy]


/-! ## Constituents and populations

For the bahuprakṛti qualification noted at 12, the Nyāsa reads the
number of the underlying constituents as plural in sense or in
expression. The number of lexical entries is independent. This distinction
matters for army units in 2 and small creatures in 8. Compare
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.2.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.8.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.12.htm .

Part identifies the relationship under discussion. Ensemble includes
participants in the musical performance. The animal size field is absent for terms
not referring to creatures. Its order compares body size with that of
the mongoose in the traditional account.
-/

inductive Part where
  | bodily | ensemble | military | other
  deriving DecidableEq

structure Constituent where
  part : Part := .other
  size : Option Ordering := none
  population : Bool := false
  pluralForm : Bool := false
  livestock : Bool := false

structure Compound where
  kind : Kind
  members : List Constituent

def many (m : Constituent) := m.population || m.pluralForm

def role (m : Constituent) : Option Part :=
  match m.part with
  | .other => none
  | .military => if many m then some .military else none
  | p => some p

def groupParts (xs : List Constituent) : Bool :=
  [Part.bodily,.ensemble,.military].any (fun p => xs.all (fun x => role x == some p)) &&
    !(xs.all (fun x => x.part == .military && x.livestock))

def small (m : Constituent) : Bool :=
  match m.size with
  | some .lt | some .eq => many m
  | _ => false

def collectiveIf (f : List Constituent → Bool) (s : Compound) : List B028.Reading :=
  if s.kind == .dvandva && 2 ≤ s.members.length && f s.members then
    B028.Policy.required.readings
  else []

def category (P : List Constituent → Prop) (q : Query Compound B028.Reading) : Prop :=
  q.site.kind = .dvandva ∧ (∃ x y l, q.site.members = x :: y :: l) ∧
  P q.site.members ∧ q.out = .collective

private theorem twoMembers (xs : List Constituent) :
    2 ≤ xs.length ↔ ∃ x y l, xs = x :: y :: l := by
  match xs with
  | [] | [_] | _ :: _ :: _ => simp

theorem collective_iff (f : List Constituent → Bool) (P : List Constituent → Prop)
    (h : ∀ xs, f xs = true ↔ P xs) (q : Query Compound B028.Reading) :
    check (collectiveIf f) q = true ↔ category P q := by
  rw [check_iff,collectiveIf,category]
  split <;> rename_i hg <;>
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,twoMembers,h,and_assoc] at hg
  · simp [hg.1,hg.2.1,hg.2.2,B028.Policy.readings]
  · simp only [← and_assoc] at hg ⊢
    simp [hg]

def populations (x : Constituent) : Prop :=
  x.population = true ∨ x.pluralForm = true

def components (xs : List Constituent) : Prop :=
  ((∀ x ∈ xs, x.part = .bodily) ∨ (∀ x ∈ xs, x.part = .ensemble) ∨
    (∀ x ∈ xs, x.part = .military ∧ populations x)) ∧
  ∃ x ∈ xs, x.part ≠ .military ∨ x.livestock = false

private theorem role_iff (x : Constituent) :
    (role x = some .bodily ↔ x.part = .bodily) ∧
    (role x = some .ensemble ↔ x.part = .ensemble) ∧
    (role x = some .military ↔ x.part = .military ∧ populations x) := by
  cases e : x.part <;> cases hp : x.population <;> simp [role,e,many,populations,hp]

theorem parts_iff (xs : List Constituent) : groupParts xs = true ↔ components xs := by
  have hb := fun x => (role_iff x).1
  have he := fun x => (role_iff x).2.1
  have hm := fun x => (role_iff x).2.2
  simp only [groupParts,List.any_cons,List.any_nil,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true', List.all_eq_true, beq_iff_eq,hb,he,hm,components]
  have alt (x : Constituent) : (x.part = .military → ¬x.livestock = true) ↔
      ¬x.part = .military ∨ ¬x.livestock = true := by
    by_cases h : x.part = .military <;> simp [h]
  simp [← Bool.not_eq_true,List.all_eq_true,alt]

-- coverage: 2.4.2 | exactParts | Require collective coordination for body parts, ensemble members or army units of a single category.
-- reading: 2.4.2 | exactParts | Kāśikā and Nyāsa distribute aṅga and require populations for army units, leaving army livestock to 12 | Analysed members with part relationship, population, source number and livestock classification before external measures | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactParts : RuleExact "2.4.2" (check (collectiveIf groupParts)) (category components) := by
  exact ⟨collective_iff _ _ parts_iff,
    ⟨⟨⟨.dvandva,[{part := .bodily},{part := .bodily}]⟩,.collective⟩,rfl⟩,
    ⟨⟨⟨.dvandva,[{part := .military},{part := .military}]⟩,.collective⟩,rfl⟩⟩

def creatures (xs : List Constituent) : Prop :=
  (∀ x ∈ xs, populations x) ∧
    (∀ x ∈ xs, ∃ o, x.size = some o ∧ o ≠ .gt)

theorem creatures_iff (xs : List Constituent) :
    xs.all small = true ↔ creatures xs := by
  have e (x : Constituent) :
      small x = true ↔ populations x ∧ ∃ o, x.size = some o ∧ o ≠ .gt := by
    rcases h : x.size with _ | (_|_|_) <;> simp [small,h,many,populations]
  simp [List.all_eq_true,e,creatures,forall_and]

-- coverage: 2.4.8 | exactCreatures | Require collective coordination for populations of small creatures through the mongoose size boundary.
-- reading: 2.4.8 | exactCreatures | Kāśikā selects ā nakulāt and Nyāsa requires plural constituents, excluding a single individual of each kind | Creature designation, relative size and the underlying number readings before count qualification | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactCreatures : RuleExact "2.4.8" (check (collectiveIf (·.all small))) (category creatures) := by
  exact ⟨collective_iff _ _ creatures_iff,
    ⟨⟨⟨.dvandva,[{size := some .lt,population := true},{size := some .lt,population := true}]⟩,
      .collective⟩,rfl⟩,
    ⟨⟨⟨.dvandva,[{size := some .lt},{size := some .lt}]⟩,.collective⟩,rfl⟩⟩


/-! ## Avyayībhāva and the supplementary classes under ca

The Kāśikā understands ca in 18 to gather cases left unexpressed.
A member pair here is supplied only when there is such a compound,
so a freestanding use of ahan or pathin cannot enter by homophony.
The lexical keys precede the samāsānta operations that produce
-aha and -patha. The adverbial use is the grammatical analysis as
a qualifier of the action, independent of compound type.
-/

inductive Initial where
  | punya | sudina | numeral | indeclinable | other
  deriving DecidableEq

inductive Terminal where
  | ahan | pathin | other
  deriving DecidableEq

structure Use where
  kind : Kind
  components : Option (Initial × Terminal)
  modifiesAction : Bool

def neutral (s : Use) : List Gender :=
  if s.modifiesAction || s.kind == .avyayibhava then [.neuter] else
    match s.components with
    | some (.punya,.ahan) | some (.sudina,.ahan)
    | some (.numeral,.pathin) | some (.indeclinable,.pathin) => [.neuter]
    | _ => []

def neutralSpec (q : Query Use Gender) : Prop :=
  q.out = .neuter ∧
    (q.site.kind = .avyayibhava ∨ q.site.modifiesAction = true ∨
      (∃ x ∈ [Initial.punya,.sudina], q.site.components = some (x,.ahan)) ∨
      (∃ x ∈ [Initial.numeral,.indeclinable], q.site.components = some (x,.pathin)))

-- coverage: 2.4.18 | exactIndeclinable | Neuter for avyayībhāva and the supplementary ahan, pathin and action-qualifying cases.
-- reading: 2.4.18 | exactIndeclinable | Kāśikā takes ca to include puṇya and sudina before ahan, numeral or indeclinable before pathin, and kriyāviśeṣaṇa | Compound classification, lexical members and syntactic use | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactIndeclinable : RuleExact "2.4.18" (check neutral) neutralSpec := by
  constructor
  · rintro ⟨⟨k,parts,v⟩,g⟩
    rw [check_iff]
    by_cases h : k = .avyayibhava
    · simp [neutral,neutralSpec,h]
    · cases v with
      | true => simp [neutral,neutralSpec]
      | false =>
        rcases parts with _ | ⟨x,y⟩
        · simp [neutral,neutralSpec,h]
        · cases x <;> cases y <;> simp [neutral,neutralSpec,h]
  · exact ⟨⟨⟨.avyayibhava,none,false⟩,.neuter⟩,rfl⟩
  · exact ⟨⟨⟨.tat .ordinary,some (.other,.ahan),false⟩,.neuter⟩,rfl⟩

end Panini.Certified.CompoundGender

