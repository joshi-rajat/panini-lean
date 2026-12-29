import Panini.RuleExact
import Panini.Certified.RecurringActs
import Panini.Certified.AugmentBans
import Panini.Certified.Obligation
import Panini.Certified.ItMarkers
import Panini.Certified.KrtQualifications

/-!
# Additional kta prescriptions and competition among primary suffixes

The first question concerns introduction of a marked suffix. The second
concerns the effect of a more specific prescription on another proposal
at the same derivational site. These are separate operations.
-/
namespace Panini.Certified.AffixCompetition

/-!
## III.2.188. Time and the scope of ca

Follow [Kāśikā III.2.188](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/),
[Nyāsa on 188](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.188.htm) and
[Padamañjarī on 188](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः).
The present heading of 123 and the affix of 187 continue. The marking
ñi is no longer a condition. The three meanings are productive. Mati
here is desire, as knowledge has its own term. We use the reading with
kānta, āśita and supta. Ca collects additional expressions, including
one expressly for the future. This is a positive extension and leaves
past niṣṭhā, role assignment in III.4 and the genitive of II.3.67
to their own rules.

Our frame and actual marked output are those of III.2.187. The
additional citation label on a lexical route identifies the evidence
for this grant, not an instruction to replace a whole root with that
string. Thus the two citations from ruṣ both give the same marked kta.
We use the cited stem without a case ending. The lexical key includes
the sense distinguished by the glossator. For example śīl is śīl
samādhau and kam is kam in kānti. Bare means bare *within* the lexical
item. An external argument of a participle does not supply a preverb
or a compound member. For amṛta the first member is negative nañ.
-/

section
open RecurringActs (Frame Query Time offer offer_iff Takes attach)
open AugmentBans (Feature)

inductive Meaning where
  | desire | knowledge | honour | different (gloss : String)
  deriving DecidableEq

/-- Comparison pieces in an independently segmented citation. Use the
sounds of the suffix after marker deletion and before sandhi, iṭ and
other context-sensitive replacements. A finite ending in ta is distinct. -/
inductive Piece where
  | companion (word : Batch.B043.Companion)
  | preverb (word : String)
  | radical (key : String)
  | participial (sounds : List Char)
  | other (sounds : List Char)
  deriving DecidableEq

structure Witness where
  stem : String
  parts : List Piece
  sense : Meaning
  start : Nat
  finish : Nat
  reference : Nat
  deriving DecidableEq

/-- The open continuation of Kāśikā's evamādayaḥ uses independent
citations. Their times describe the activity designated by the word,
not the time of an inferred consequence. Cf. the distinction in
[Nyāsa on II.3.67](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.67.htm).
The input is a lexicon of witnesses in the relevant tradition, with
stem boundaries and root senses already analyzed. Absence of one is
lack of positive evidence. No completeness of a corpus is assumed. -/
structure Use where
  f : Frame
  meaning : Meaning
  features : List Feature := []
  witnesses : List Witness := []

inductive Route where
  | meaning
  | citation (stem : String)
  deriving DecidableEq

structure Test where
  x : Use
  route : Route
  out : RecurringActs.Decision

def Test.word (q : Test) : Query := ⟨q.x.f,q.out⟩

def trial (x : Use) (r : Route) : Test := ⟨x,r,(attach x.f "kta").out⟩

def witnessStem (f : Frame) :=
  [Piece.companion f.u] ++ f.intervening.map Piece.preverb ++
    [.radical f.root,.participial ['t','a']]

def more (x : Use) (w : Witness) :=
  w.sense == x.meaning && decide (w.start ≤ w.reference ∧ w.reference ≤ w.finish) &&
    w.parts == witnessStem x.f

def More (x : Use) (s : String) :=
  ∃ w ∈ x.witnesses, w.stem = s ∧ w.sense = x.meaning ∧
    w.start ≤ w.reference ∧ w.reference ≤ w.finish ∧
    w.parts.reverse = .participial ['t','a'] :: .radical x.f.root ::
      (x.f.intervening.reverse.map Piece.preverb ++ [.companion x.f.u])

theorem more_iff (x : Use) (s : String) :
    s ∈ (x.witnesses.filter (more x)).map Witness.stem ↔ More x s := by
  have eq (w : Witness) :
      w.parts.reverse = .participial ['t','a'] :: .radical x.f.root ::
        (x.f.intervening.reverse.map Piece.preverb ++ [.companion x.f.u]) ↔
        w.parts = witnessStem x.f := by
    constructor
    · intro h
      simpa [witnessStem] using congrArg List.reverse h
    · rintro h
      simp [h,witnessStem]
  simp only [More,List.mem_map,List.mem_filter,more,eq,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq,and_assoc,and_comm,and_left_comm]

/-- Preverbs in surface order. Keep the empty upapada slot and nañ
distinct from all ordinary nominal companions. -/
def antecedents (f : Frame) : Option (List String) :=
  match f.u with
  | .bare => some f.intervening
  | .preverb p => some (p :: f.intervening)
  | .nominal "nañ" _ _ => some ("nañ" :: f.intervening)
  | _ => none

/-- Each tuple relates an analyzed lexical host to an actual quotation.
For hṛṣ we distinguish the ordinary aniṭ entry from the seṭ one, which
also gives hṛṣṭa in the hair construction. See
[Kāśikā VII.2.22,28,29](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/).
-/
def quotes : List ((List String × String) × String) :=
  [(([],"śīl"),"śīlita"), (([],"rakṣ"),"rakṣita"), (([],"kṣam"),"kṣānta"),
   ((["ā"],"kruś"),"ākruṣṭa"), (([],"juṣ"),"juṣṭa"),
   (([],"ruṣ"),"ruṣṭa"), (([],"ruṣ"),"ruṣita"),
   ((["abhi","vi","ā"],"hṛ"),"abhivyāhṛta"),
   (([],"hṛṣu.alīka"),"hṛṣṭa"), (([],"tuṣ"),"tuṣṭa"), (([],"kam"),"kānta"),
   ((["sam"],"yam"),"saṃyata"), ((["ud"],"yam"),"udyata"),
   ((["nañ"],"mṛṅ"),"amṛta"), (([],"svap"),"supta"), (([],"śīṅ"),"śayita"),
   ((["ā"],"aś.eat"),"āśita"), (([],"lip"),"lipta"), (([],"tṛp"),"tṛpta")]

def reading (x : Use) (p : List String × String) :=
  antecedents x.f == some p.1 && x.f.root == p.2

def named (x : Use) :=
  (quotes.filter fun p => reading x p.1).map Prod.snd

def Quoted (x : Use) (s : String) :=
  ∃ ps, antecedents x.f = some ps ∧ ((ps,x.f.root),s) ∈ quotes

theorem named_iff (x : Use) (s : String) : s ∈ named x ↔ Quoted x s := by
  simp only [named,Quoted,List.mem_map,List.mem_filter,reading,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨ps,r⟩,u⟩,⟨mem,h,e⟩,eq⟩
    simp only at h e eq
    subst r u
    exact ⟨ps,h,mem⟩
  · rintro ⟨ps,h,mem⟩
    exact ⟨_,⟨mem,h,rfl⟩,rfl⟩

/-- For these two quotations consult the independent iṭ prescriptions
of VII.2. Ordinary augmentation does not yield the quoted stems. -/
def bareIt (rule : AugmentBans.Input → List AugmentBans.Output) (x : Use) :=
  let a := AugmentBans.kta x.f.root x.f.root
  AugmentBans.run rule (AugmentBans.trial {a with features := x.features})

def Hair (x : Use) :=
  x.f.root = "hṛṣ.tuṣṭi" ∧
  (Feature.headHair ∈ x.features ∨ Feature.bodyHair ∈ x.features)

def Hardship (x : Use) :=
  x.f.root = "kaṣ" ∧ (Feature.painful ∈ x.features ∨
    Feature.causesPain ∈ x.features ∨ Feature.impenetrable ∈ x.features)

theorem hair_iff (x : Use) :
    (x.f.root == "hṛṣ.tuṣṭi" && bareIt AugmentBans.hairs x) = true ↔ Hair x := by
  rw [Bool.and_eq_true,beq_iff_eq,Hair]
  apply and_congr_right
  intro h
  unfold bareIt
  rw [AugmentBans.exactHairs.iff_spec]
  simp [AugmentBans.Hairs,AugmentBans.Nistha,AugmentBans.trial,AugmentBans.kta,
    ← AugmentBans.bare_iff,h]

theorem hard_iff (x : Use) : bareIt AugmentBans.hard x = true ↔ Hardship x := by
  unfold bareIt
  rw [AugmentBans.exactHard.iff_spec]
  simp [Hardship,AugmentBans.Hard,AugmentBans.Nistha,AugmentBans.trial,
    AugmentBans.kta,← AugmentBans.bare_iff]

/-- The open remainder cannot silently transfer a named stem to
another lexical family or turn the expressly future kaṣṭa into a
present-tense citation. -/
def otherStems (x : Use) :=
  ((x.witnesses.filter (more x)).map Witness.stem).filter
    (fun s => s != "kaṣṭa" && !(quotes.map Prod.snd).contains s)

def Further (x : Use) (s : String) :=
  More x s ∧ s ≠ "kaṣṭa" ∧ ∀ p, (p,s) ∉ quotes

theorem further_iff (x : Use) (s : String) : s ∈ otherStems x ↔ Further x s := by
  rw [otherStems,List.mem_filter,more_iff]
  simp [Further,List.mem_map]

def presentRoutes (x : Use) :=
  let direct := if [Meaning.desire,.knowledge,.honour].contains x.meaning then
                    [Route.meaning] else []
  let hair := if antecedents x.f == some [] &&
                  (x.f.root == "hṛṣ.tuṣṭi" && bareIt AugmentBans.hairs x)
              then ["hṛṣṭa"] else []
  direct ++ (named x ++ hair ++ otherStems x).map Route.citation

def Principal (s : Meaning) := s = .desire ∨ s = .knowledge ∨ s = .honour

def Current (x : Use) : Route → Prop
  | .meaning => Principal x.meaning
  | .citation s => Quoted x s ∨
      (antecedents x.f = some [] ∧ Hair x ∧ s = "hṛṣṭa") ∨ Further x s

theorem current_iff (x : Use) (r : Route) :
    r ∈ presentRoutes x ↔ Current x r := by
  have single {α : Type} (a b : α) (t : Bool) :
      a ∈ (if t then [b] else []) ↔ t = true ∧ a = b := by
    cases t <;> simp
  unfold presentRoutes
  cases r <;>
    simp only [List.mem_append,List.mem_map,single,Current,Principal,
      Bool.and_eq_true,hair_iff,beq_iff_eq,named_iff,further_iff]
  · simp
  · have h := hair_iff x
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    simp [h,and_assoc,or_assoc]

def routes (x : Use) : List Route :=
  match x.f.time with
  | .present => presentRoutes x
  | .future => if antecedents x.f == some [] && bareIt AugmentBans.hard x then
                  [.citation "kaṣṭa"] else []
  | _ => []

def Routes (x : Use) (r : Route) :=
  (x.f.time = .present ∧ Current x r) ∨
    (x.f.time = .future ∧ antecedents x.f = some [] ∧
      Hardship x ∧ r = .citation "kaṣṭa")

theorem routes_iff (x : Use) (r : Route) : r ∈ routes x ↔ Routes x r := by
  cases e : x.f.time <;> simp [routes,e,Routes,current_iff,hard_iff]
  simp [and_assoc]

def expandedKta (q : Test) :=
  offer q.word ((routes q.x).contains q.route) ["kta"]

def ExpandedKta (q : Test) :=
  Routes q.x q.route ∧ Takes q.word "kta"

private def hardUse : Use :=
  ⟨{root := "kaṣ",time := .future},.different "difficulty",[.causesPain],[]⟩

-- coverage: 3.2.188 | exactExpandedKta | Grant kta in three productive present senses and via ca in the cited and additionally witnessed present expressions, with future kaṣṭa separate.
-- reading: 3.2.188 | exactExpandedKta | Kāśikā with Nyāsa and Padamañjarī on ca as anuktasamuccaya, reading kānta and supta, before the independent role rules | Lexical dhātu and time, meaning and preceding members, features for the quoted stems, independent timed lexical witnesses for the open remainder and proposed marked formation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.188.htm
theorem exactExpandedKta : RuleExact "3.2.188" expandedKta ExpandedKta := by
  refine ⟨?_,⟨trial hardUse (.citation "kaṣṭa"),by decide⟩,
    ⟨trial {hardUse with features := []} (.citation "kaṣṭa"),by decide⟩⟩
  intro q
  simp [expandedKta,offer_iff,ExpandedKta,routes_iff]

/-- Even an additional citation cannot dispense with the full marked
output. For the general branch neither indicators nor an attested
example are required. -/
theorem productive (x : Use) (out : RecurringActs.Decision) :
    expandedKta ⟨x,.meaning,out⟩ ↔
      x.f.time = .present ∧ Principal x.meaning ∧
      out = .grant (RecurringActs.build x.f x.f.root "kta") := by
  simp [exactExpandedKta.iff_spec,ExpandedKta,Routes,Current,Test.word,
    Takes,RecurringActs.TakesAs,RecurringActs.formation_iff,and_assoc]

private def known : Use := ⟨{root := "jñā"},.knowledge,[],[]⟩
private def anger : Use := ⟨{root := "ruṣ"},.different "anger",[],[]⟩

theorem splitFrom187 :
    expandedKta (trial known .meaning) ∧
    ¬ RecurringActs.presentKta (trial known .meaning).word ∧
    ¬ expandedKta (trial {known with f := {known.f with time := .past}} .meaning) ∧
    ¬ expandedKta {trial known .meaning with out := (attach known.f "ktavatu").out} ∧
    expandedKta (trial anger (.citation "ruṣṭa")) ∧
    expandedKta (trial anger (.citation "ruṣita")) ∧
    ¬ expandedKta (trial anger .meaning) ∧
    ¬ expandedKta (trial {hardUse with f := {hardUse.f with time := .present}}
        (.citation "kaṣṭa")) := by decide

/-- The variant sṛpta reported by Padamañjarī is useful as a test of
a separately supplied citation. The numerical intervals encode only
relative order. Reinterpreting it as past or supplying another verbal
suffix defeats this route. -/
private def variant : Witness :=
  ⟨"sṛpta",[.companion .bare,.radical "sṛp",.participial ['t','a']],
    .different "creep",1,3,2⟩

private def extra (w : Witness) :=
  trial ⟨{root := "sṛp"},.different "creep",[],[w]⟩ (.citation "sṛpta")

theorem evidenceMatters :
    expandedKta (extra variant) ∧
    ¬ expandedKta (extra {variant with reference := 4}) ∧
    ¬ expandedKta (extra {variant with parts :=
      [.companion .bare,.radical "sṛp",.participial "tavat".toList]}) ∧
    ¬ expandedKta (extra {variant with sense := .different "another sense"}) := by decide

theorem prefixMatters :
    let say : Use := ⟨{root := "hṛ",u := .preverb "abhi",intervening := ["vi","ā"]},
      .different "utter",[],[]⟩
    let bad := {say with f := {say.f with intervening := ["ā","vi"]}}
    expandedKta (trial say (.citation "abhivyāhṛta")) ∧
    ¬ expandedKta (trial bad (.citation "abhivyāhṛta")) ∧
    ¬ expandedKta {trial say (.citation "abhivyāhṛta") with out := (attach bad.f "kta").out} :=
  by decide

end

/-!
## III.1.94. The optional displacement of a general kṛt proposal

We take the **local** interpretation formulated as principles 1–3 in
[Takeo Kagaya, Vāsarūpa-vidhi and its deviations, pp. 41–42](https://www.jstage.jst.go.jp/article/ibk/56/3/56_KJ00005180864/_pdf).
See also [Kāśikā III.1.94](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.94.htm),
[Padamañjarī on 94](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/प्रथमः_पादः) and
[Mahābhāṣya on 94](https://sa.wikisource.org/wiki/महाभाष्यम्/तृतीयोऽध्यायः/प्रथमः_पादः).
This gives a definite boundary at both ends of the striyām
adhikāra and continues the general principle after III.3.112.
We take the Padamañjarī's second view that the source of the
*exception* determines whether the striyām exclusion applies.
A feminine referent on its own does not suffice, nor does the mere
appearance of the word striyām in the prescribing sūtra.

An optional displacement leaves two alternative *affixed* formations.
There is no zero-affix option. We compare the forms in instruction
after discounting markers, before later substitutions or disappearance.
For example the bare material of kvip remains relevant even when its
realization is empty. Our phone input is the normalized citation with
it occurrences already identified by I.3, omitting recitation fillers
and abstracting from accent. A separate key identifies the complete
marked suffix, including in the case of homophonous residues.

The query distinguishes the local rule from the result after the three
further paribhāṣās 67–69 (Kagaya, principles 4–6, pp. 43–44). We compute
both. Neither asks for a final word after all independent prescriptions
such as an express vā, a lexical nipātana, or a niyama. These can alter
the answer. Concrete interactions below show why the distinction matters.

### Determining the general and special domains

This rule presupposes the ordinary applicabilities, as distinguished
from the effect one has on the other. We give them as normalized
conditions on a common derivation. Each condition is an alternative
of bundles of elementary facts. For example the object rule applies
when the notion is that of an agent and the linked nominal is its
object. The special ā-final rule further requires the final vowel and
absence of a preverb. Negative facts like absence of a preverb must
be established in the input analysis. This is the positive form of a
rule's tests, after expanding any lexical inclusions. When dependence
between features matters, supply the requirements closed under the
relevant implications or equivalently the corresponding alternatives
of fully analyzed cases.

No general/special labels or lists of winners are supplied. As in the
Padamañjarī's comparison of dhātumātra with dhātuviśeṣa, the exception
would have no domain of its own if the general rule took precedence,
whereas the general rule can apply elsewhere. The universal comparison
below is decidable without enumerating all environments. Equal domains
and merely intersecting domains do not establish this relation.
-/

inductive Fact where
  | sense (value : String)
  | rootClass (value : String)
  | construction (value : String)
  | feature (name value : String)
  deriving DecidableEq

abbrev Conditions := List (List Fact)

def applies (d : Conditions) (x : List Fact) : Bool :=
  d.any fun branch => branch.all x.contains

def Applies (d : Conditions) (x : List Fact) :=
  ∃ b ∈ d, ∀ t ∈ b, t ∈ x

theorem applies_iff (d : Conditions) (x : List Fact) :
    applies d x ↔ Applies d x := by
  simp [applies,Applies,List.any_eq_true,List.all_eq_true]

def covers (a b : Conditions) := b.all (applies a)

def Encompasses (a b : Conditions) :=
  ∀ x, Applies b x → Applies a x

theorem covers_iff (a b : Conditions) : covers a b ↔ Encompasses a b := by
  simp only [covers,List.all_eq_true,applies_iff]
  constructor
  · rintro h _ ⟨j,m,sub⟩
    obtain ⟨k,n,le⟩ := h j m
    exact ⟨k,n,fun t ht => sub t (le t ht)⟩
  · intro h j m
    exact h j ⟨j,m,fun _ e => e⟩

def moreSpecific (a b : Conditions) :=
  covers b a && !covers a b

def Narrower (a b : Conditions) :=
  (∀ fs, Applies a fs → Applies b fs) ∧ ∃ fs, Applies b fs ∧ ¬ Applies a fs

theorem moreSpecific_iff (a b : Conditions) : moreSpecific a b ↔ Narrower a b := by
  simp [moreSpecific,Bool.not_eq_true',← Bool.not_eq_true,covers_iff,
    Encompasses,Narrower]

/-! ### Marker comparison and the additional restrictions -/

open ItMarkers (Block Retention)
open Batch.B008 (Phone oral)

/-- Use the same retained pieces as in I.3.9. This total operation
also accepts a form in which there is no marker to remove. -/
def retained (form : List Block) := form.flatMap Block.overt

theorem retained_iff (form : List Block) (xs : List Phone) :
    retained form = xs ↔ Retention form xs := by
  constructor
  · rintro rfl
    induction form with
    | nil => exact .nil
    | cons p ps ih =>
      cases p with
      | sound s => exact .keep s ih
      | it f r => exact .omit f r ih
  · intro h
    induction h <;> simp_all [retained,Block.overt]

def Distinct (a b : List Block) :=
  ¬ ∃ s, Retention a s ∧ Retention b s

theorem different_iff (a b : List Block) :
    (retained a != retained b) = true ↔ Distinct a b := by
  simp [Distinct,← retained_iff]
  exact ne_comm

/-- The lakāras and replacements for them are distinguished from a
direct suffix. The original position survives substitution. -/
inductive Origin where
  | direct | lakara (name : String) | substitute (original : String)
  deriving DecidableEq

structure Suffix where
  item : Obligation.Affix
  citation : List Block
  origin : Origin := .direct
  deriving DecidableEq

structure Prescription where
  suffix : Suffix
  domain : Conditions
  deriving DecidableEq

def feminineBlock (r : Catalog.Ref) :=
  r.a == 3 && r.p == 3 && decide (93 < r.n ∧ r.n < 113)

def FeminineBlock (r : Catalog.Ref) :=
  r.a = 3 ∧ r.p = 3 ∧ 94 ≤ r.n ∧ r.n ≤ 112

theorem feminine_iff (r : Catalog.Ref) :
    feminineBlock r ↔ FeminineBlock r := by
  have h : 93 < r.n ∧ r.n < 113 ↔ 94 ≤ r.n ∧ r.n ≤ 112 := by omega
  simp [feminineBlock,FeminineBlock,h,and_assoc]

/-- For the additional restrictions see the ranges printed above the
examples on p. 43. III.2.178 is the observed further use after 177.
III.3.116 imposes compounding on the lyuṭ of 115 and keeps its grant.
The special kta here is that of the *neuter* rule, not past niṣṭhā
or either of the present extensions. Similarly, the tumun here is
the wish construction, not the kāla construction of III.3.167. -/
def restrictedSource (r : Catalog.Ref) :=
  r.a == 3 && ((r.p == 2 && decide (134 < r.n ∧ r.n ≤ 178)) ||
    (r.p == 3 && ([114,115,116,117,158].contains r.n ||
      decide (125 < r.n ∧ r.n < 131))))

def RestrictedSource (r : Catalog.Ref) :=
  r.a = 3 ∧
    ((r.p = 2 ∧ 135 ≤ r.n ∧ r.n ≤ 178) ∨
     (r.p = 3 ∧ ((114 ≤ r.n ∧ r.n ≤ 117) ∨ r.n = 158 ∨
        (126 ≤ r.n ∧ r.n ≤ 130))))

theorem restricted_iff (r : Catalog.Ref) :
    restrictedSource r ↔ RestrictedSource r := by
  simp [restrictedSource,RestrictedSource,and_assoc]
  omega

inductive Stage where
  | localRule | withParibhasas
  deriving DecidableEq

def relax (stage : Stage) (specific general : Suffix) :=
  let r := specific.item.source
  (retained specific.citation != retained general.citation) &&
    !feminineBlock r &&
    (stage == .localRule ||
     (!restrictedSource r && (specific.origin == .direct || general.origin == .direct)))

def Freedom (stage : Stage) (specific general : Suffix) : Prop :=
  Distinct specific.citation general.citation ∧
    ¬ FeminineBlock specific.item.source ∧
    (stage = .withParibhasas →
      ¬ RestrictedSource specific.item.source ∧
      (specific.origin ≠ .direct → general.origin = .direct))

theorem relax_iff (stage : Stage) (s g : Suffix) :
    relax stage s g ↔ Freedom stage s g := by
  cases stage <;> simp only [relax,Freedom,Bool.and_eq_true,Bool.or_eq_true,
    different_iff,Bool.not_eq_true',← Bool.not_eq_true,feminine_iff,restricted_iff,
    beq_iff_eq] <;> simp [and_assoc]
  by_cases h : s.origin = .direct <;> simp [h]

/-! ### A common verbal site and the alternatives actually offered

The two prescriptions appear in arbitrary order. Each is a positive
proposal before conflict resolution, carrying its ordinary environment.
We consider the competition between these two only. This local operation
does not choose a priority for two unrelated rules. For simultaneous
proposals such as ṇvul and tṛc one can compare the exception to each.
-/

inductive Member where
  | nominal (key : String)
  | preverb (key : String)
  deriving DecidableEq

structure Site where
  before : List Member
  base : Obligation.Basis
  facts : List Fact

inductive Component where
  | prior (m : Member)
  | base (b : Obligation.Basis)
  | ending (s : Suffix)
  deriving DecidableEq

abbrev Word := List Component

def adjoin (x : Site) (s : Suffix) : Word :=
  x.before.map Component.prior ++ [.base x.base,.ending s]

def Bears (x : Site) (s : Suffix) (w : Word) :=
  w.reverse = .ending s :: .base x.base :: x.before.reverse.map Component.prior

theorem bears_iff (x : Site) (s : Suffix) (w : Word) :
    Bears x s w ↔ w = adjoin x s := by
  constructor
  · intro h
    unfold Bears at h
    simpa [adjoin] using congrArg List.reverse h
  · rintro rfl
    simp [Bears,adjoin]

def rootSite (x : Site) := match x.base with
  | .verbal _ => true
  | _ => false

theorem rootSite_iff (x : Site) : rootSite x ↔ Obligation.IsVerbal x.base := by
  cases h : x.base <;> simp [rootSite,h,Obligation.IsVerbal]

def applicable (x : Site) (a : Prescription) :=
  Obligation.isKrt a.suffix.item && applies a.domain x.facts

def ordered (st : Stage) (x : Site) (a b : Prescription) :=
  if rootSite x && applicable x a && applicable x b && moreSpecific a.domain b.domain then
    let forms := if relax st a.suffix b.suffix then [a,b] else [a]
    forms.map fun t => adjoin x t.suffix
  else []

def Conflict (x : Site) (a b : Prescription) :=
  Obligation.IsVerbal x.base ∧ Obligation.Krt a.suffix.item ∧ Obligation.Krt b.suffix.item ∧
  Applies a.domain x.facts ∧ Narrower a.domain b.domain

def FromPair (st : Stage) (x : Site) (a b : Prescription) (w : Word) :=
  Conflict x a b ∧
    (Bears x a.suffix w ∨ (Freedom st a.suffix b.suffix ∧ Bears x b.suffix w))

theorem conflict_iff (x : Site) (a b : Prescription) :
    (rootSite x && applicable x a && applicable x b &&
      moreSpecific a.domain b.domain) = true ↔ Conflict x a b := by
  simp only [applicable,Conflict,Bool.and_eq_true,rootSite_iff,Obligation.isKrt_iff,
    applies_iff,moreSpecific_iff]
  constructor
  · rintro ⟨⟨⟨v,ha,h⟩,hb,_⟩,e⟩
    exact ⟨v,ha,hb,h,e⟩
  · rintro ⟨v,ha,hb,h,e⟩
    exact ⟨⟨⟨v,ha,h⟩,hb,e.1 _ h⟩,e⟩

theorem ordered_iff (st : Stage) (x : Site) (a b : Prescription) (w : Word) :
    w ∈ ordered st x a b ↔ FromPair st x a b w := by
  unfold ordered
  simp only [FromPair,bears_iff]
  split
  · rename_i h
    have c := (conflict_iff x a b).mp h
    by_cases f : Freedom st a.suffix b.suffix <;>
      simp [relax_iff,c,f]
  · rename_i h
    simp [mt (conflict_iff x a b).mpr h]

structure Contest where
  stage : Stage
  site : Site
  first : Prescription
  second : Prescription
  result : Word

def options (q : Contest) :=
  ordered q.stage q.site q.first q.second ++ ordered q.stage q.site q.second q.first

def resolve (q : Contest) := (options q).contains q.result

def ResolveSpec (q : Contest) :=
  FromPair q.stage q.site q.first q.second q.result ∨
  FromPair q.stage q.site q.second q.first q.result

/-!
### Examples from III.1.94

For vi-kṣip the two ordinary agent affixes ṇvul and tṛc are compared
separately with ka. For go-dā the two sources differ in their markers
but the residue is a on both sides. All examples keep technical suffix
identity through this step. The field site.base denotes the current
verbal base, including a derivational layer when applicable.
-/

private def rule (p n : Nat) (key : String) (bs : List Block) (env : Conditions)
    (origin := Origin.direct) : Prescription :=
  ⟨⟨⟨key,⟨3,p,n⟩,false⟩,bs,origin⟩,env⟩

private def a := Block.sound (oral .a)
private def t := Block.sound (.c (.stop .dental .voiceless))
private def k := Block.it (.c (.stop .velar .voiceless)) []
private def nn := Block.it (.c (.stop .retroflex .nasal)) []
private def l := Block.it (.c .l) []
private def c := Block.it (.c (.stop .palatal .voiceless)) []
private def n := Block.it (.c (.stop .dental .nasal)) []
private def v := Block.sound (.c .v)
private def u := Block.sound (oral .u)
private def rv := Block.sound (oral .vocalicR)

private def actor := Fact.sense "agent"
private def obj := Fact.construction "object upapada"
private def finalA := Fact.rootClass "final ā"
private def plain := Fact.construction "no preverb"
private def ik := Fact.rootClass "ik penultimate"

private def nvul := rule 1 133 "ṇvul" [nn,v,u,l] [[actor]]
private def trc := rule 1 133 "tṛc" [t,rv,c] [[actor]]
private def ka := rule 1 135 "ka" [k,a]
  [[actor,ik],[actor,.rootClass "jñā"],[actor,.rootClass "prīñ"],[actor,.rootClass "kṝ.scatter"]]
private def an := rule 2 1 "aṇ" [a,nn] [[actor,obj]]
private def unprefixed := rule 2 3 "ka" [k,a] [[actor,finalA,obj,plain]]

private def present (site : Site) (x y result : Prescription)
    (stage := Stage.localRule) : Contest :=
  ⟨stage,site,x,y,adjoin site result.suffix⟩

private def throwSite : Site := ⟨[.preverb "vi"],.verbal "kṣip",[actor,ik]⟩
private def giveSite : Site :=
  ⟨[.nominal "go"],.verbal "dā",[actor,finalA,plain,obj]⟩

-- coverage: 3.1.94 | exactCompetition | At a shared verbal site compute optional blocking of a general kṛt by a differently shaped exception outside the feminine heading, separating the further paribhāṣās.
-- reading: 3.1.94 | exactCompetition | Kagaya principles 1–3, taking the special source for astriyām and marker-free instructional form, with a separate comparison after principles 4–6 before independent rules and usage exceptions | Verbal site, normalized applicability conditions and facts, marked proposals with origin and tiṅ analysis, stage and proposed full affixed word | https://www.jstage.jst.go.jp/article/ibk/56/3/56_KJ00005180864/_pdf
theorem exactCompetition : RuleExact "3.1.94" resolve ResolveSpec := by
  refine ⟨?_,⟨present throwSite nvul ka nvul,by decide⟩,
    ⟨present giveSite an unprefixed an,by decide⟩⟩
  intro q
  simp [resolve,options,ordered_iff,ResolveSpec]

/-- The stricter domain is computed from the rules, independently of
their presentation order. -/
theorem swap (q : Contest) :
    resolve {q with first := q.second,second := q.first} = resolve q := by
  simp [resolve,options,Bool.or_comm]

theorem generalOrSpecific (st : Stage) (x : Site) (s g : Prescription) (w : Word)
    (h : Conflict x s g) :
    resolve ⟨st,x,s,g,w⟩ ↔
      Bears x s.suffix w ∨ (Freedom st s.suffix g.suffix ∧ Bears x g.suffix w) := by
  have ne : ¬ Conflict x g s := by
    intro k'
    obtain ⟨fs,m,absent⟩ := h.2.2.2.2.2
    exact absent (k'.2.2.2.2.1 fs m)
  simp [exactCompetition.iff_spec,ResolveSpec,FromPair,h,ne]

theorem neverBare (q : Contest) (ok : resolve q) :
    ∃ stem s, q.result = stem ++ [.base q.site.base,.ending s] := by
  have h := exactCompetition.iff_spec q |>.mp ok
  rcases h with ⟨_,h|⟨_,h⟩⟩ | ⟨_,h|⟨_,h⟩⟩ <;>
    exact ⟨_,_,(bears_iff _ _ _).mp h⟩

/-- Project an actual object construction, keeping the verbal key, all
nominals and all preverbs. The facts relevant to the two competing
prescriptions are extracted prior to the decision. -/
def fromObject (r w last : String) (prior preverbs : List String) : Site :=
  ⟨(prior ++ [w]).map Member.nominal ++ preverbs.reverse.map Member.preverb,
    .verbal r,[actor,obj] ++ (if last == "ā" then [finalA] else []) ++
      (if preverbs.isEmpty then [plain] else [])⟩

/-- For any unprefixed ā-final root in this construction both earlier
rules produce an affixed form. Only the ka form survives comparison.
The two different sequences of it markers do not create a choice. -/
theorem sharedObject (r w : String) (prior : List String) :
    let f : AgentNouns.Frame :=
      {base := .root r,word := w,last := "ā",preceding := prior}
    let x := fromObject r w f.last prior f.prep
    KrtQualifications.objectAn (AgentNouns.attach f an.suffix.item.name) ∧
    AgentNouns.longA (AgentNouns.attach f unprefixed.suffix.item.name) ∧
    options (present x an unprefixed an) = [adjoin x unprefixed.suffix] := by
  refine ⟨?_,?_,?_⟩
  · simp [KrtQualifications.objectAn,AgentNouns.offer,AgentNouns.attach,an,rule]
  · simp [AgentNouns.longA,AgentNouns.object,AgentNouns.plain,AgentNouns.offer,
      AgentNouns.attach,unprefixed,rule]
  · rfl

theorem objectContrast :
    let x := fromObject "dā" "go" "ā" [] ["pra","sam"]
    let f : AgentNouns.Frame := {base := .root "dā",word := "go",last := "ā",prep := ["pra","sam"]}
    KrtQualifications.objectAn (AgentNouns.attach f "aṇ") ∧
    ¬ AgentNouns.longA (AgentNouns.attach f "ka") ∧
    options (present x an unprefixed an) = [] ∧
    resolve (present giveSite an unprefixed unprefixed) ∧
    ¬ resolve (present giveSite an unprefixed an .withParibhasas) := by decide

private def fem := Fact.feature "gender" "feminine"
private def act := Fact.sense "action"
private def derived := Fact.rootClass "affix-final"
private def ktin := rule 3 94 "ktin" [k,t,.sound (oral .i),n] [[act,fem]]
private def shortA := rule 3 102 "a" [a] [[act,fem,derived]]

theorem feminineContrast :
    let x : Site := ⟨[],.verbal "cikīrṣ",[act,fem,derived]⟩
    let y := {throwSite with facts := fem :: throwSite.facts}
    retained ktin.suffix.citation ≠ retained shortA.suffix.citation ∧
    options (present x ktin shortA ktin) = [adjoin x shortA.suffix] ∧
    options (present y ka nvul ka) = [adjoin y ka.suffix,adjoin y nvul.suffix] ∧
    resolve (present y trc ka trc .withParibhasas) ∧
    ¬ feminineBlock ⟨3,3,93⟩ ∧ feminineBlock ⟨3,3,94⟩ ∧
    feminineBlock ⟨3,3,112⟩ ∧ ¬ feminineBlock ⟨3,3,113⟩ := by decide

/-- Two ordinary alternatives, domains which merely intersect,
a lost preverb, and a nominal input all fail for different reasons. -/
theorem scopeContrast :
    let both := {throwSite with facts := obj :: throwSite.facts}
    let lost := adjoin {throwSite with before := []} trc.suffix
    options (present throwSite nvul trc trc) = [] ∧
    applicable both an ∧ applicable both ka ∧
    options (present both an ka ka) = [] ∧
    ¬ resolve {present throwSite ka trc trc with result := lost} ∧
    ¬ resolve (present {throwSite with base := .nominal "go"} ka trc trc) := by decide

/-! ### The provisional answer vs. the additional principles

Cf. [Paribhāṣāvṛtti on tācchīlika](https://vishvasa.github.io/tipiTaka/shAstrapiTaka/vyAkaraNa/paribhAShAvRtteH/).
At alaṃ-kṛñ, check both grants with the ordinary III.2.135–136
operations, then contrast the two stages. The compact rootClass
below stands for the entire class defined by Habitual.IshnuRoots.
The two senses supplied together are present agenthood and the
disjunction of the three conditions of III.2.134.
-/

private def typical := Fact.construction "present disposition, custom or excellence"
private def family := Fact.rootClass "III.2.136 combinations and free roots"
private def trn := rule 2 135 "tṛn" [t,rv,n] [[actor,typical]]
private def ish := rule 2 136 "iṣṇuc"
  [.sound (oral .i),.sound (.c .ss),.sound (.c (.stop .retroflex .nasal)),u,c]
  [[actor,typical,family]]

private def adorn (s : Suffix) : Habitual.Query :=
  {stem := .root "kṛñ",front := [.word "alam"],readings := [.disposition]
   result := .give [.prior (.word "alam"),.base (.root "kṛñ"),.krt s.item.name]}

theorem tacContrast :
    let x : Site := ⟨[.nominal "alam"],.verbal "kṛñ",[actor,typical,family]⟩
    Habitual.grant (adorn trn.suffix) "tṛn" ∧ Habitual.ishnu (adorn ish.suffix) ∧
    resolve (present x trn ish trn) ∧
    options (present x trn ish trn .withParibhasas) = [adjoin x ish.suffix] ∧
    resolve (present x ish nvul nvul) ∧
    ¬ resolve (present x ish nvul nvul .withParibhasas) := by decide

/-- The source, not merely the name of the suffix, locates the
additional restrictions on neuter kta and desiderative tumun. -/
theorem sourceContrast :
    restrictedSource ⟨3,3,114⟩ ∧ ¬ restrictedSource ⟨3,2,102⟩ ∧
    ¬ restrictedSource ⟨3,2,188⟩ ∧
    restrictedSource ⟨3,3,158⟩ ∧ ¬ restrictedSource ⟨3,3,167⟩ ∧
    restrictedSource ⟨3,3,126⟩ ∧ restrictedSource ⟨3,3,130⟩ ∧
    ¬ restrictedSource ⟨3,3,131⟩ := by decide

theorem twoLakaraOrigins (x : Site) (s g : Prescription) (w : Word)
    (h : Conflict x s g) (hs : s.suffix.origin ≠ .direct)
    (hg : g.suffix.origin ≠ .direct) :
    resolve ⟨.withParibhasas,x,s,g,w⟩ ↔ w = adjoin x s.suffix := by
  have block : ¬ Freedom .withParibhasas s.suffix g.suffix :=
    fun f => hg ((f.2.2 rfl).2 hs)
  simp [generalOrSpecific _ _ _ _ _ h,block,bears_iff]

end Panini.Certified.AffixCompetition
