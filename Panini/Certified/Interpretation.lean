import Panini.RuleExact
import Panini.Substitution
import Panini.Context
import Panini.Catalog

/-!
# Some rules where the commentary changes the algorithm

For 1.1.38 the incomplete number paradigm is an unreliable operational
test. The Bālamanoramā points out the false positives ubhaya and
pacatikalpam. We take the restrictive enumeration, with the boundaries
explained by the Tattvabodhinī on the same page. No attempt is made to
conflate it with the Nyāsa's account of the three numbers.

An analysis is a base followed by a stack of derivational layers, inner
to outer. A taddhita layer records the source of the *affix* before
surface substitutions and lopa. For instance, edhāc in 5.3.46 replaces
dhā, so the taddhita layer is still in the first interval. Neither an
inner occurrence nor adding an unrelated affix with a similar sound is
sufficient. The source is the prescription of the suffix actually
selected, not every rule that mentions that suffix. We rely on the
underlying morphological parse to supply this provenance.

* tasil through the dhā section, before pāśap, 5.3.7–46.
* śas through the ḍāc section, before samāsānta, 5.4.42–67.
* ām and am, 5.4.11–12. Repetition, 5.4.17–20 (including the
  optional dhā and retained kṛtvasuc).
* tasi of 4.3.113, with the sense of 4.3.112. The other tasi beginning
  in 5.4.44 is covered by the second interval. With uras, the
  additional yat at 4.3.114 is a new prescription, while retained
  tasi still has the issuer 4.3.113. See
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.114.htm .
* The vati of tena tulyam and its continuations, 5.1.115–117. The
  Vedic svārtha use in 5.1.118 is not included in this reading.
* nā and nāñ, 5.2.27.

Compare the alternative treatment of Vedic vati in the Nyāsa on
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.118.htm .
-/

namespace Panini.Certified.Interpretation

open Catalog (Ref)

inductive Layer where
  | taddhita (issuer : Ref)
  | primary (name : String)
  | compound (member : String)
  | other (name : String)
  deriving DecidableEq

def ranges : List (Nat × Nat × Nat × Nat) :=
  [(5,3,7,46),(5,4,42,67),(5,4,11,12),(5,4,17,20),(4,3,113,113),(5,1,115,117),(5,2,27,27)]

def hit (r : Ref) (window : Nat × Nat × Nat × Nat) :=
  let (a,p,first,last) := window
  (r.a,r.p) == (a,p) && first ≤ r.n && r.n ≤ last

def classify (history : List Layer) : Bool :=
  match history.getLast? with
  | some (.taddhita r) => ranges.any (hit r)
  | _ => false

def listed (r : Ref) : Prop :=
  (r.a = 5 ∧ r.p = 3 ∧ 7 ≤ r.n ∧ r.n < 47) ∨
  (r.a = 5 ∧ r.p = 4 ∧ 42 ≤ r.n ∧ r.n < 68) ∨
  (r = ⟨5,4,11⟩ ∨ r = ⟨5,4,12⟩) ∨
  (r.a = 5 ∧ r.p = 4 ∧ 17 ≤ r.n ∧ r.n ≤ 20) ∨
  r = ⟨4,3,113⟩ ∨
  (r.a = 5 ∧ r.p = 1 ∧ 115 ≤ r.n ∧ r.n < 118) ∨
  r = ⟨5,2,27⟩

theorem boundaries (r : Ref) : ranges.any (hit r) = true ↔ listed r := by
  cases r
  simp only [ranges,List.any_cons,List.any_nil, Bool.or_eq_true, Bool.false_eq_true, or_false,listed]
  simp [hit,and_assoc]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr Iff.rfl (or_congr ?_ (or_congr ?_ ?_))))) <;> omega

def adverb (history : List Layer) : Prop :=
  ∃ front r, history = front ++ [.taddhita r] ∧ listed r

theorem by_outer_affix (history : List Layer) : classify history = true ↔ adverb history := by
  constructor
  · unfold classify
    cases h : history.getLast? with
    | none => simp
    | some entry =>
      cases entry with
      | taddhita r =>
        intro test
        obtain ⟨front,hf⟩ := List.getLast?_eq_some_iff.mp h
        exact ⟨front,r,hf,(boundaries _).mp test⟩
      | _ => simp
  · rintro ⟨front,r,rfl,h⟩
    simpa only [classify, List.getLast?_concat, boundaries] using h

inductive Uras where
  | tasi | yat

def urasLayer : Uras → Layer
  | .tasi => .taddhita ⟨4,3,113⟩
  | .yat => .taddhita ⟨4,3,114⟩

theorem uras_contrast (history : List Layer) :
    classify (history ++ [urasLayer .tasi]) = true ∧
    classify (history ++ [urasLayer .yat]) = false := by
  simp only [classify,List.getLast?_concat,urasLayer]
  decide

-- coverage: 1.1.38 | exactIndeclinable | Grant avyaya to a derivative precisely when its outer taddhita belongs to the vārttika enumeration.
-- reading: 1.1.38 | exactIndeclinable | Bālamanoramā and Tattvabodhinī on the restrictive enumeration. The vati range ends with tad arham. This avoids classifying defective number paradigms such as ubhaya by their gaps alone. | Parsed layers of the current stem, identifying the source of the actual suffix in this edition before replacement or lopa, with retained tasi at 4.3.114 traced to its original prescription 4.3.113. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.38.htm
theorem exactIndeclinable : RuleExact "1.1.38" classify adverb :=
  ⟨by_outer_affix,⟨[.taddhita ⟨5,3,10⟩],by decide⟩,
    ⟨[.taddhita ⟨5,3,10⟩,.taddhita ⟨5,3,47⟩],by decide⟩⟩


/-!
For 1.1.51 use the first Ṇ. Read r as the pratyāhāra r–l and
pair it by proximity to the two vocalic liquids (Bālamanoramā).
The input is the entire nominated replacement, not its first vowel.
Its segments retain quantity in mātrās, pitch and nasality. A base
represents all its savarṇa variants where applicable. The two inserted
consonants have no pitch or vowel length. The action returns the
whole replacement including that consonant. An unaltered replacement
has no license *from this rule*.
-/

structure Phone where
  base : Sound
  time : Nat := 0
  pitch : Option Nat := none
  nasal : Bool := false
  deriving DecidableEq

def trill : Phone := {base := .r}
def lateral : Phone := {base := .l}

structure Change where
  old : Phone
  proposed : List Phone
  actual : List Phone

def withLiquid (q : Change) :=
  let out := Substitution.rapara Phone.base trill lateral q.old q.proposed
  out != q.proposed && out == q.actual

def liquid (q : Change) : Prop :=
  ∃ v, q.proposed = [v] ∧ (v.base = .a ∨ v.base = .i ∨ v.base = .u) ∧
    ((q.old.base = .«ṛ» ∧ q.actual = [v,trill]) ∨
     (q.old.base = .«ḷ» ∧ q.actual = [v,lateral]))

private theorem liquid_iff (q : Change) : withLiquid q = true ↔ liquid q := by
  have table : decode .a 1 = [.a,.i,.u] := by decide
  obtain ⟨old,body,out⟩ := q
  match body with
  | [] | _ :: _ :: _ => simp [withLiquid,Substitution.rapara,liquid]
  | [v] =>
    by_cases hr : old.base = .«ṛ»
    · simp [withLiquid,Substitution.rapara,liquid,table,hr]
      split <;> simp_all [eq_comm] <;> (intro _ ha hi; exact Or.resolve_left (Or.resolve_left (by assumption) ha) hi)
    · by_cases hl : old.base = .«ḷ»
      · simp [withLiquid,Substitution.rapara,liquid,table,hl]
        split <;> simp_all [eq_comm] <;> (intro _ ha hi; exact Or.resolve_left (Or.resolve_left (by assumption) ha) hi)
      · simp [withLiquid,Substitution.rapara,liquid,hr,hl]

def testLiquid (src : Sound) (result : Phone) : Change :=
  let longA : Phone := {base := .a, time := 2}
  ⟨{base := src, time := 1}, [longA], [longA,result]⟩

theorem contrasting_liquids :
    withLiquid (testLiquid .«ṛ» trill) = true ∧
    withLiquid (testLiquid .«ḷ» lateral) = true ∧
    withLiquid (testLiquid .«ḷ» trill) = false ∧
    withLiquid {testLiquid .«ṛ» trill with proposed := [{base := .a},{base := .k}]} = false :=
  by decide

-- coverage: 1.1.51 | exactLiquid | A single aṆ replacement for ṛ or ḷ is accompanied immediately by r or l respectively, preserving its sound features.
-- reading: 1.1.51 | exactLiquid | Nyāsa on a single replacement at proposal time, with Bālamanoramā on the first Ṇ, the r–l pratyāhāra and the two vocalic liquids. An initial a in a longer substitute does not suffice. | Source segment, whole nominated replacement and proposed result, with savarṇa family, duration, pitch and nasality. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.51.htm
theorem exactLiquid : RuleExact "1.1.51" withLiquid liquid :=
  ⟨liquid_iff,⟨testLiquid .«ḷ» lateral, by decide⟩,
   ⟨testLiquid .«ḷ» trill, by decide⟩⟩


/-!
### When a qualification extends to the whole

The grammatical analysis identifies the principal and subordinate
expressions. The principal may be explicit, inherited or inferred from the
construction. The Nyāsa explains why reversing their roles gives incorrect
results. The proposal asks about the scope of a citation in a rule, not
about replacing that entire scope. With no extension we still test the
cited expression itself. In particular a cited word in an affix rule
does not normally extend to a longer word that happens to end in it.

The supplied denotation of a nonphonemic name can be any lexical or
structural predicate on a nonempty group. It is applied only to the
candidate piece. The scope operator must discover that piece. A phoneme
denotation always concerns exactly one segment. Citations use resolved
morphological tokens so that an accidental homonym need not match.
-/

structure Token where
  sound : Sound
  entry : Nat
  features : List Nat
  matras : Nat := 1

inductive Citation where
  | phonemes (test : Token → Bool)
  | ugit (denotes : List Token → Bool)
  | general (denotes : List Token → Bool)

def recognizes : Citation → List Token → Bool
  | .phonemes test, [x] => test x
  | .phonemes _, _ => false
  | .ugit f, xs | .general f, xs => f xs

inductive Use where
  | compounding | suffix | ordinary
  deriving DecidableEq

inductive Role where
  | principal | noPrincipal | qualifiesExplicit | qualifiesInherited | qualifiesImplied
  deriving DecidableEq

structure Extent where
  citation : Citation
  usage : Use
  role : Role
  locativeForPreceding : Bool
  unit : List Token

inductive Span where
  | alone | atEnd | atStart

def span (e : Extent) : Span :=
  match e.role with
  | .principal | .noPrincipal => .alone
  | _ =>
    match e.citation with
    | .phonemes _ => if e.locativeForPreceding then .atStart else .atEnd
    | .ugit _ => .atEnd
    | .general _ => if e.usage == .ordinary then .atEnd else .alone

def recognize (e : Extent) : Bool :=
  let test := recognizes e.citation
  match span e with
  | .atEnd => Context.tadanta test e.unit
  | .alone => !e.unit.isEmpty && test e.unit
  | .atStart => (e.unit.head?).any (fun x => test [x])

def qualifier (e : Extent) : Prop :=
  e.role = .qualifiesExplicit ∨ e.role = .qualifiesInherited ∨ e.role = .qualifiesImplied

def initial (e : Extent) : Prop :=
  qualifier e ∧ (∃ members, e.citation = .phonemes members) ∧ e.locativeForPreceding = true

def extended (e : Extent) : Prop :=
  qualifier e ∧ ¬ initial e ∧
  (e.usage = .ordinary ∨ (∃ f, e.citation = .ugit f) ∨ ∃ members, e.citation = .phonemes members)

def designates (e : Extent) : Prop :=
  (initial e ∧ ∃ x rest, e.unit = x :: rest ∧ recognizes e.citation [x] = true) ∨
  (extended e ∧ ∃ pre x rest, e.unit = pre ++ x :: rest ∧
    recognizes e.citation (x :: rest) = true) ∨
  (¬initial e ∧ ¬extended e ∧ e.unit ≠ [] ∧ recognizes e.citation e.unit = true)

private theorem selection (e : Extent) :
    (span e = .atStart ↔ initial e) ∧ (span e = .atEnd ↔ extended e) := by
  obtain ⟨c,k,r,b,xs⟩ := e
  cases r <;> cases c <;> simp [span,initial,extended,qualifier]
  all_goals first | cases b <;> cases k <;> simp

theorem extent_iff (e : Extent) : recognize e = true ↔ designates e := by
  have a := (selection e).1
  have b := (selection e).2
  unfold designates
  rw [← a, ← b]
  cases h : span e with
  | atEnd => simp [h,recognize,Context.tadanta_iff]
  | atStart => cases hu : e.unit <;> simp [h,hu,recognize]
  | alone => simp [h,recognize]

def letter (phoneme : Sound) : Token := ⟨phoneme,0,[],1⟩
def vowelTest : Extent :=
  ⟨.phonemes (fun x => x.sound == .i),.suffix,.qualifiesInherited,false,[letter .c,letter .i]⟩

/-- Duration from the analysis matters even for a single phoneme.
At 4.1.95 t excludes long ā in śubhaṃyā and kīlālapā. The operation
must preserve that restriction when it tests the last token.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.95.htm -/
def atInj (before : List Token) (duration : Nat) : Extent :=
  ⟨.phonemes (fun x => x.sound == .a && x.matras == 1),.suffix,.qualifiesInherited,
    false, before ++ [{letter .a with matras := duration}]⟩

theorem short_a_only (before : List Token) (duration : Nat) :
    recognize (atInj before duration) = true ↔ duration = 1 := by
  induction before with
  | nil => simp [recognize,span,atInj,Context.tadanta,recognizes,letter]
  | cons x xs ih =>
    simp only [recognize,span,atInj,List.cons_append] at ih ⊢
    cases xs <;> simp [Context.tadanta, recognizes, letter] at *
    exact ih

-- coverage: 1.1.72 | exactScope | Test direct or final qualification with the compound and suffix limits, phoneme and ugit exceptions, and initial scope for the locative phoneme condition.
-- reading: 1.1.72 | exactScope | Kāśikā with Nyāsa. The cited qualifier extends to a whole ending in it. Compounding and suffix rules retain direct reference except for ugit or sound citations. A locative phoneme governing a preceding operation tests the beginning. | Analyzed principal and qualifier roles, type of prescription, denotation of the expression including any single-segment length or feature restriction, locative dependency and full operand. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.72.htm
theorem exactScope : RuleExact "1.1.72" recognize designates :=
  ⟨extent_iff, ⟨vowelTest,by decide⟩,
    ⟨{vowelTest with locativeForPreceding := true},by decide⟩⟩


/-!
### Restriction to the closest offered replacement

The inventory of candidates is supplied by a separate operation.
The Kāśikā and Nyāsa motivate priority of place over duration
(i → e instead of a) and a conjunction of properties of effort
(h → gh, neither kh nor g). We implement their superlative as the
following explicit comparison. Within the relevant dimensions a
closest candidate must use exactly the source places if possible.
This accounts for daṇḍāgram, where ā matches a exactly and
the extra palatal or labial component excludes e and o.
Otherwise a shared place is sufficient to beat a disjoint
alternative. This is important for the Nyāsa on 1.1.48. In the
absence of an exact match, either component of a mixed place can
supply the nearest short vowel before the separate ik restriction.
See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.48.htm .
For each
competitor with the same degree of agreement in place it
must also match every other relevant property that competitor
matches. Incomparable partial matches cannot on their own
establish a best answer. Multiple items in the same best class
are possible. The rule restricts an already supplied choice.
It does not prescribe a tie-breaker or license a surface form
by itself. The comparison withholds judgment if no best
class can be established by these criteria.

The input supplies the features relevant to the comparison, including
the sense index for comparison by meaning. All place features of the
source are separate. Thus a palatal match is available even when e
has both palatal and guttural articulation. Empty lists mean that
an axis supplies no evidence. No ordering or proximity value is an
input. The output retains every actual proposed form which survives.
-/

inductive Place where
  | guttural | palatal | retroflex | dental | labial | nasal | other (key : Nat)
  deriving DecidableEq

inductive Attribute where
  | sense (key : Nat)
  | quantity (matras : Nat)
  | voiced (value : Bool)
  | resonant (value : Bool)
  | closed (value : Bool)
  | aspirated (value : Bool)
  | nasal (value : Bool)
  | effort (key : Nat)
  deriving DecidableEq

structure Profile where
  name : String
  places : List Place := []
  features : List Attribute := []
  deriving DecidableEq

structure Contest where
  original : Profile
  pool : List Profile
  answer : Profile

private def preserves {α : Type} [DecidableEq α] (base left right : List α) :=
  base.all fun property => !(left.contains property) || right.contains property

private def covers {α : Type} (base left right : List α) : Prop :=
  ∀ x ∈ left, x ∈ base → x ∈ right

private theorem covers_iff {α : Type} [DecidableEq α] (base left right : List α) :
    preserves base left right = true ↔ covers base left right := by
  simp [preserves,covers,List.all_eq_true]
  constructor
  · intro h x hx hb
    exact (h x hb).resolve_left (by simpa using hx)
  · intro h x hb
    by_cases hx : x ∈ left
    · exact Or.inr (h x hx hb)
    · exact Or.inl hx

def samePlaces (a b : Profile) : Bool :=
  a.places.all b.places.contains && b.places.all a.places.contains

def identical (a b : Profile) := ∀ location, location ∈ a.places ↔ location ∈ b.places

theorem samePlaces_iff (a b : Profile) : samePlaces a b = true ↔ identical a b := by
  simp [identical,samePlaces,List.all_eq_true]
  exact ⟨fun ⟨u,w⟩ x => ⟨u x,w x⟩,fun h => ⟨fun x => (h x).mp,fun x => (h x).mpr⟩⟩

def shared (base x : Profile) := base.places.any x.places.contains

def overlaps (base x : Profile) : Prop := ∃ p ∈ x.places, p ∈ base.places

theorem shared_iff (base x : Profile) : shared base x = true ↔ overlaps base x := by
  simp [shared,List.any_eq_true,overlaps,and_comm]

def placeTest (base x y : Profile) : Bool :=
  if samePlaces base y then samePlaces base x
  else !shared base y || shared base x

def asClose (base x y : Profile) : Prop :=
  (identical base y → identical base x) ∧ (overlaps base y → overlaps base x)

theorem placeTest_iff (base x y : Profile) :
    placeTest base x y = true ↔ asClose base x y := by
  by_cases h : identical base y
  · simp [placeTest,asClose,samePlaces_iff,h]
    rintro hx ⟨p,_,hp⟩
    exact ⟨p,(hx p).mp hp,hp⟩
  · simp only [placeTest,asClose,samePlaces_iff,h, if_false, false_implies,
      true_and, ← shared_iff]
    cases shared base x <;> cases shared base y <;> decide

def atLeastAsClose (base x y : Profile) : Bool :=
  placeTest base x y &&
    (!(placeTest base y x) || preserves base.features y.features x.features)

def survivors (base : Profile) (xs : List Profile) :=
  xs.filter fun proposed => xs.all (atLeastAsClose base proposed)

def nearest (q : Contest) := (survivors q.original q.pool).contains q.answer

/-- Require an exact place match if one is available. A partial place
match comes next, then no place match. Among equally close places,
cover every attainable agreement on the other active dimensions. -/
def best (q : Contest) : Prop :=
  q.answer ∈ q.pool ∧
    (∀ y ∈ q.pool, asClose q.original q.answer y) ∧
    (∀ y ∈ q.pool,
      asClose q.original y q.answer →
      covers q.original.features y.features q.answer.features)

theorem best_iff (q : Contest) : nearest q = true ↔ best q := by
  simp only [nearest, List.contains_iff_mem, survivors, List.mem_filter,
    List.all_eq_true, best, atLeastAsClose, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', covers_iff, placeTest_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    refine ⟨fun y hy => (h y hy).1, ?_⟩
    intro y hy hm
    rcases (h y hy).2 with miss|win
    · rw [(placeTest_iff _ _ _).mpr hm] at miss
      contradiction
    · exact win
  · rintro ⟨places,other⟩ y hy
    refine ⟨places y hy, ?_⟩
    cases h : placeTest q.original y q.answer
    · exact Or.inl rfl
    · exact Or.inr (other y hy ((placeTest_iff _ _ _).mp h))

theorem best_equivalence (src x y : Profile) (pool : List Profile)
    (hx : x ∈ survivors src pool) (hy : y ∈ survivors src pool) :
    atLeastAsClose src x y = true ∧ atLeastAsClose src y x = true := by
  simp only [survivors,List.mem_filter,List.all_eq_true] at hx hy
  exact ⟨hx.2 _ hy.1,hy.2 _ hx.1⟩

theorem unresolved :
    survivors {name := "source", features := [.quantity 1, .voiced true]}
      [{name := "same time", features := [.quantity 1]},
       {name := "same voice", features := [.voiced true]}] = [] := by decide

def iSound : Profile := ⟨"i",[.palatal],[.quantity 1]⟩
def aSound : Profile := ⟨"a",[.guttural],[.quantity 1]⟩
def eSound : Profile := ⟨"e",[.guttural,.palatal],[.quantity 2]⟩
def oSound : Profile := ⟨"o",[.guttural,.labial],[.quantity 2]⟩

def longA : Profile := ⟨"ā",[.guttural],[.quantity 2]⟩

theorem exact_then_partial :
    survivors aSound [eSound,oSound,longA] = [longA] ∧
    survivors iSound [aSound,eSound,oSound] = [eSound] ∧
    survivors ⟨"u",[.labial],[.quantity 1]⟩ [aSound,eSound,oSound] = [oSound] :=
  by decide

def uSound : Profile := ⟨"u",[.labial],[.quantity 1]⟩
def rSound : Profile := ⟨"ṛ",[.retroflex],[.quantity 1]⟩
def lSound : Profile := ⟨"ḷ",[.dental],[.quantity 1]⟩
def shorts := [aSound,iSound,uSound,rSound,lSound]

/-- Before and after restricting the shortening to ik. -/
theorem components :
    survivors eSound shorts = [aSound,iSound] ∧
    survivors {eSound with name := "ai"} shorts = [aSound,iSound] ∧
    survivors oSound shorts = [aSound,uSound] ∧
    survivors {oSound with name := "au"} shorts = [aSound,uSound] ∧
    survivors eSound shorts.tail = [iSound] ∧
    survivors oSound shorts.tail = [uSound] := by decide

def articulation (voiced aspirated : Bool) (nasal : Bool := false) : List Attribute :=
  [.voiced voiced,.resonant voiced,.closed voiced,.aspirated aspirated,.nasal nasal]
def fromH : Profile := ⟨"h",[.guttural],articulation true true⟩
def velars : List Profile :=
  [⟨"k",[.guttural],articulation false false⟩,⟨"kh",[.guttural],articulation false true⟩,
   ⟨"g",[.guttural],articulation true false⟩,⟨"gh",[.guttural],articulation true true⟩,
   ⟨"ṅ",[.guttural,.nasal],articulation true false true⟩]

/-- 7.3.52 offers the velar row. Keeping oral and nasal effort distinct
rules out ṅ for j. The source examples are pāka and tyāga.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.52.htm -/
theorem velar_series :
    survivors ⟨"c",[.palatal],articulation false false⟩ velars =
      [⟨"k",[.guttural],articulation false false⟩] ∧
    survivors ⟨"j",[.palatal],articulation true false⟩ velars =
      [⟨"g",[.guttural],articulation true false⟩] := by decide

theorem four_axes :
    survivors iSound [aSound,eSound,oSound] = [eSound] ∧
    survivors fromH velars = [⟨"gh",[.guttural],articulation true true⟩] ∧
    survivors {name := "kroṣṭu", features := [.sense 1]}
      [{name := "kroṣṭṛ", features := [.sense 1]}, {name := "other", features := [.sense 2]}] =
        [{name := "kroṣṭṛ", features := [.sense 1]}] ∧
    survivors {name := "short", features := [.quantity 1]}
      [{name := "u", features := [.quantity 1]}, {name := "ū", features := [.quantity 2]}] =
        [{name := "u", features := [.quantity 1]}] := by decide

-- coverage: 1.1.50 | exactClosest | Retain the greatest similarity class from a prior prescription, testing articulatory place before other similarities.
-- reading: 1.1.50 | exactClosest | Kāśikā and Nyāsa on place priority and combined effort. The formal reading requires exact agreement of place sets where available and otherwise prefers a shared component to none, as in Nyāsa 1.1.48, comparing meaning, effort and duration after identical place matches. A mere incomparable partial match is insufficient. No surface tie-break is inferred. | Offered alternatives, their forms and relevant articulatory, semantic, effort and quantity features, and the proposed choice. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.50.htm
theorem exactClosest : RuleExact "1.1.50" nearest best :=
  ⟨best_iff,⟨⟨iSound,[aSound,eSound,oSound],eSound⟩,by decide⟩,
   ⟨⟨iSound,[aSound,eSound,oSound],aSound⟩,by decide⟩⟩

end Panini.Certified.Interpretation
