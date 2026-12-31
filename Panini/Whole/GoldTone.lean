import Panini.Whole.GodsTone
import Panini.Whole.KinJoin
import Panini.Certified.PitchConditions
import Panini.Certified.Quantity

/-!
# Which rājakumāra can keep the king's accent?

The Kāśikā gives opposite minimal pairs. With brāhmaṇa or kumāra the
royal first member may keep its accent only in apposition. Before
pratyenas it may do so only as the genitive dependent. In the former
environment ārya can keep a *svarita*, even though the two first members
have the same vowel count. Here the caller supplies neither compound
analysis nor accent. We recover both, and drop the n in the resulting
rāja- without changing the number of pitch slots.

* Kāśikā, Puṣpā edition, 6.2.58–60 for the contrasts including pitch marks
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
* Nyāsa under 58–59 for viśeṣaṇa, ṇyat and the n-marked royal formation.
  Under 60 we take the Kāśikā's rājapratyenas, leaving aside the
  Nyāsa's allusion to aluk in abuse.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.58.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.59.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.60.htm
* Kāśikā and Nyāsa on mutual restriction (lemma 2.1.57), genitive
  composition, and why the ban on the latter still leaves the former
  possible with two genitive supports. Kāśikā on common denotation.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.56.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.8.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.11.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.42.htm
* Kāśikā on the affix accents, distinction of ṇyat from yat, and
  compound final high (including consonant-final members).
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.185.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.197.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.214.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.223.htm
* Kāśikā on final n, specifically rājapuruṣa after loss of genitive suP.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.7.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.8.htm

Scope is the joined branch in the cited five lexical pairs. Positive
singular subantas in the nominative or genitive, ordinary relational
genitives with these person-denoting heads, no vocatives or abuse.
Occurrences, cases, reference, comparison classes, predication grounds,
unit identity and dependency edges are given independently. The history
of each first lexeme is fixed at the accent stage. Internal suP loss and
nominal pada status are presumed. The output is a stem and primary tier,
before external inflection and dependent recitation accents. Both-genitive
examples and extension of the relational reading to ārya-kumāra are
predictions of this scope. No general root derivation, 6.2.55–57 or 61,
other compound formations, or other pitch competitions are included.

GodsTone establishes the ordinary pitch and supplies the modifier
interface. ChargeJoin's artisan reading and the interrogatives of
SharedModifiers do not distinguish these titles or the pratyenas reversal.
-/

namespace Panini.Whole.GoldTone

open Batch Certified
open CompoundPitch (Beat Pitch)

inductive Title where
  | noble | king
  deriving DecidableEq

inductive Head where
  | brahmin | youth | rival
  deriving DecidableEq

def Title.key : Title → String
  | .noble => "ārya"
  | .king => "rājan"

def Head.key : Head → String
  | .brahmin => "brāhmaṇa"
  | .youth => "kumāra"
  | .rival => "pratyenas"

def Head.slp : Head → String
  | .brahmin => "brAhmaRa"
  | .youth => "kumAra"
  | .rival => "pratyenas"

/-! The two overt affix histories are projections to just the relevant
markers and the vowel-bearing pieces. The first member's original pitch
is computed before compounding. Both possible positions are tested
against the same derivation, including the stronger ṇyat conditions. -/

def history : Title → AccentBases.Form
  | .noble => {base := "Ar",ending := "ya",key := "f",markers := ['R','t']}
  | .king => {base := "rAj",ending := "an",markers := ['n']}

abbrev Two := Pitch × Pitch

def source (k : Title) (p : Two) :=
  let q : AccentBases.Ask := ⟨history k,[GodsTone.lower p.1,GodsTone.lower p.2]⟩
  let initial := {q with out := [.udatta,.low]}
  let d := if k == .noble then AccentRemainders.Derivative.nyat else .other
  AccentBases.nasal q ||
    (PitchConditions.falling q &&
      !AccentRemainders.fromYat ⟨initial,d⟩ && !AccentRemainders.fromNyat ⟨initial,d⟩)

def original : Title → Two
  | .noble => (.low,.svarita)
  | .king => (.high,.low)

-- connects: Panini.Certified.PitchConditions | Panini.Certified.AccentBases | source_iff | The two histories assign different primary accents to the very two positions available for retention.
theorem source_iff (k : Title) (p : Two) : source k p = true ↔ p = original k := by
  simp only [source,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    AccentBases.exactNasals.iff_spec,PitchConditions.exactFalling.iff_spec,
    AccentRemainders.exactYat.iff_spec,AccentRemainders.exactNyat.iff_spec,
    AccentBases.Nasal,PitchConditions.Falling,AccentRemainders.FromYat,
    AccentRemainders.FromNyat,AccentBases.Initial,AccentBases.Peak]
  obtain ⟨u,v⟩ := p
  cases k <;> cases u <;> cases v <;> decide

def lexical (k : Title) : Two :=
  ([(Pitch.high,Pitch.low),(.low,.svarita)].find? (source k)).getD (.low,.low)

theorem lexical_eq (k : Title) : lexical k = original k := by
  have eq (p : Two) : source k p = decide (p = original k) := by
    rw [Bool.eq_iff_iff,source_iff,decide_eq_true_eq]
  cases k <;> simp [lexical,List.find?,eq,original]

/-! All source tokens have a technical case, an occurrence identifier
and a contextual comparison class for the modifier test. -/

inductive Slot where
  | nom | gen
  deriving DecidableEq

def Slot.sup : Slot → B018.Sup
  | .nom => 0
  | .gen => 15

def Slot.vibhakti : Slot → B023.Vibhakti
  | .nom => .nom
  | .gen => .gen

structure Token where
  id : Nat
  unitId : Nat
  ref : Nat
  ground : Nat
  slot : Slot
  possible : List Nat

def Token.term (x : Token) (key : String) : CompoundScope.Term :=
  ⟨⟨x.id,key,.sup x.slot.sup⟩,x.unitId,x.ref,x.ground,false⟩

structure Input where
  left : Title
  right : Head
  x : Token
  y : Token
  links : List (Nat × Nat)

def pair (i : Input) : GodsTone.Pair :=
  let f := history i.left
  let t := lexical i.left
  ⟨⟨i.x.term i.left.key,f.base ++ f.ending,⟨t.1,.low⟩,[⟨t.2,.low⟩]⟩,
   ⟨i.y.term i.right.key,i.right.slp,⟨.low,.low⟩,[⟨.low,.low⟩,⟨.low,.high⟩]⟩⟩

/-- One unit each, normalized to the original lexemes in the cited
descriptive senses, including the counterexample under 6.2.60. -/
def citations : List AttributeUsage.Citation :=
  [[[("ārya","noble"),("brāhmaṇa","brahmin")]],
   [[("ārya","noble"),("kumāra","youth")]],
   [[("rājan","king"),("brāhmaṇa","brahmin")]],
   [[("rājan","king"),("kumāra","youth")]],
   [[("rājan","king"),("pratyenas","pratyenas")]]]

def Title.sense : Title → String
  | .noble => "noble"
  | .king => "king"

def Head.sense : Head → String
  | .brahmin => "brahmin"
  | .youth => "youth"
  | .rival => "pratyenas"

def attributes (i : Input) : GodsTone.Attribute :=
  {modifier := i.left.sense,head := i.right.sense,domainM := i.x.possible,
   domainH := i.y.possible,attestations := citations}

def gen (i : Input) : CompoundLimits.Gen :=
  {pair := ⟨⟨i.x.id,i.left.key,some i.x.slot.vibhakti⟩,
             ⟨i.y.id,i.right.key,some i.y.slot.vibhakti⟩,i.links⟩
   dependentRef := i.x.ref,headRef := i.y.ref}

def Listed (k : Title) (h : Head) := k = .king ∨ h ≠ .rival

theorem cited (k : Title) (h : Head) :
    AttributeUsage.Warrant (k.key,k.sense) (h.key,h.sense) citations true ↔ Listed k h := by
  unfold AttributeUsage.Warrant AttributeUsage.Fixed AttributeUsage.Free Listed
  cases k <;> cases h <;>
    simp [Title.key,Title.sense,Head.key,Head.sense,citations,AttributeUsage.lotus]

def Common (i : Input) := Listed i.left i.right ∧ i.x.id ≠ i.y.id ∧ i.x.unitId = i.y.unitId

def Describes (i : Input) :=
  Common i ∧ i.x.slot = i.y.slot ∧ i.x.ref = i.y.ref ∧ i.x.ground ≠ i.y.ground ∧
    i.x.ref ∈ i.x.possible ∧ i.y.ref ∈ i.y.possible ∧
    (∃ z ∈ i.x.possible, z ∉ i.y.possible) ∧ (∃ z ∈ i.y.possible, z ∉ i.x.possible)

def Linked (i : Input) :=
  (i.x.id,i.y.id) ∈ i.links ∨ (i.y.id,i.x.id) ∈ i.links

def Depends (i : Input) :=
  Common i ∧ i.x.slot = .gen ∧ i.x.ref ≠ i.y.ref ∧ Linked i

def qualify (i : Input) :=
  i.x.slot == i.y.slot && GodsTone.forms (pair i) (.attribute (attributes i))

def relate (i : Input) :=
  (i.left == .king || i.right != .rival) && i.x.unitId == i.y.unitId &&
    (GenitiveJoin.plans (gen i)).contains (GenitiveJoin.joined (gen i))

theorem qualify_iff (i : Input) : qualify i = true ↔ Describes i := by
  rw [qualify,Bool.and_eq_true,beq_iff_eq,GodsTone.forms_iff]
  simp only [GodsTone.Formed,GodsTone.modify,attributes,pair,AttributeUsage.Reading.key,
    Token.term,cited,AttributeUsage.Linked,CompoundScope.Related,CompoundScope.Subanta,
    AttributeUsage.Narrows,Describes,Common]
  by_cases e : i.x.ref = i.y.ref
  · simp [e,eq_comm (a := i.y.unitId),and_assoc,and_left_comm,and_comm]
  · simp [e,Ne.symm e]

theorem general_iff (i : Input) :
    GenitiveJoin.general (gen i) = true ↔
      i.x.id ≠ i.y.id ∧ i.x.slot = .gen ∧ Linked i := by
  cases e : i.x.slot <;>
    simp [GenitiveJoin.general_iff,CompoundLimits.Source,Coordination.Supported,gen,
      Slot.vibhakti,e,Linked,and_assoc]

theorem blocked_iff (i : Input) :
    GenitiveJoin.Barred (gen i) ↔ i.x.ref = i.y.ref := by
  simp [GenitiveJoin.Barred,gen,CompoundLimits.Restricted,GenitiveJoin.Present,
    GenitiveJoin.Place,eq_comm (a := i.x.ref)]

theorem relate_iff (i : Input) : relate i = true ↔ Depends i := by
  have clear : ¬ GenitiveJoin.Withheld (gen i) := by simp [GenitiveJoin.Withheld,gen]
  simp [relate,GenitiveJoin.join_iff,← GenitiveJoin.general_iff,general_iff,blocked_iff,
    clear,Depends,Common,Listed,and_assoc,and_left_comm,and_comm]

inductive Kind where
  | description | dependent
  deriving DecidableEq

def Formed (i : Input) : Kind → Prop
  | .description => Describes i
  | .dependent => Depends i

def choose (i : Input) : Option Kind :=
  if relate i then some .dependent else if qualify i then some .description else none

theorem choose_iff (i : Input) (k : Kind) : choose i = some k ↔ Formed i k := by
  have disjoint : Describes i → ¬ Depends i := fun h g => g.2.2.1 h.2.2.1
  cases k <;> by_cases e : Depends i
  · have h : ¬ Describes i := fun d => disjoint d e
    simp [choose,relate_iff,e,Formed,h]
  · simp [choose,relate_iff,e,Formed,qualify_iff]
  · simp [choose,relate_iff,e,Formed]
  · simp [choose,relate_iff,e,Formed]

/-- A general genitive proposal really exists with these two genitives.
The bar denies that route, leaving the ordered modifier compound. -/
-- connects: Panini.Whole.GenitiveJoin | Panini.Whole.GodsTone | both_genitive | A common referent defeats 2.2.8 while mutual narrowing still permits the modifier construction.
theorem both_genitive (i : Input) (h : Describes i) (s : i.x.slot = .gen) (l : Linked i) :
    i.y.slot = .gen ∧ GenitiveJoin.general (gen i) = true ∧
    GenitiveJoin.plans (gen i) = [GenitiveJoin.phrase (gen i)] ∧
    choose i = some .description := by
  have g := (general_iff i).mpr ⟨h.1.2.1,s,l⟩
  exact ⟨h.2.1.symm.trans s,g,GenitiveJoin.blocked _ ((GenitiveJoin.general_iff _).mp g)
    ((blocked_iff _).mpr h.2.2.1),(choose_iff ..).mpr h⟩

/-! The designation is recomputed on the formed tatpuruṣa. A head
that has a genitive ending of its own need not govern a genitive. -/

def shared (i : Input) :=
  Quantity.karmadharaya ⟨some .tatpurusa,(pair i).x.term.referent,
    (pair i).y.term.referent,[]⟩

theorem shared_iff (i : Input) : shared i = true ↔ i.x.ref = i.y.ref := by
  rw [shared,Quantity.exactKarmadharaya.iff_spec]
  simp [Quantity.coreferential,Quantity.Group.members,pair,Token.term,
    eq_comm (a := i.x.ref)]

def site (i : Input) : CompoundPitch.Boundary :=
  {(pair i).site with form := if shared i then .karmadharaya else .genitive}

def designation : Kind → CompoundPitch.Construction
  | .description => .karmadharaya
  | .dependent => .genitive

theorem classified (i : Input) (k : Kind) (f : Formed i k) :
    (site i).form = designation k := by
  cases k with
  | description =>
    have h : Describes i := f
    simp [site,shared_iff,h.2.2.1,designation]
  | dependent =>
    have h : Depends i := f
    simp [site,shared_iff,h.2.2.1,designation]

def retain (i : Input) :=
  let q : CompoundPitch.Query := ⟨site i,CompoundPitch.score (site i) .lexical⟩
  let trial := fun g => CompoundPitch.applyPitch .lexical true g q
  trial (CompoundPitch.titles "ārya") || trial (CompoundPitch.titles "rājan") ||
    trial CompoundPitch.pratyenas

def Eligible (i : Input) (k : Kind) :=
  (k = .description ∧ (i.right = .brahmin ∨ i.right = .youth)) ∨
  (k = .dependent ∧ i.left = .king ∧ i.right = .rival)

-- connects: Panini.Certified.Quantity | Panini.Certified.CompoundPitch | retain_iff | The designation of the admitted pair selects opposite retention environments for the title heads and pratyenas.
theorem retain_iff (i : Input) (k : Kind) (f : Formed i k) :
    retain i = true ↔ Eligible i k := by
  have a : (site i).x.key = i.left.key := rfl
  have b : (site i).y.key = i.right.key := rfl
  simp only [retain,Bool.or_eq_true,CompoundPitch.exactNoble.iff_spec,
    CompoundPitch.exactRoyal.iff_spec,CompoundPitch.exactRival.iff_spec,
    CompoundPitch.Allow,CompoundPitch.Title,CompoundPitch.realizes_iff,or_true,
    and_true,classified i k f,a,b]
  cases u : i.left <;> cases v : i.right <;> cases k <;>
    simp [designation,Eligible,u,v,Title.key,Head.key]

/-! Realization of the optional and the ordinary contours. -/
def finalTier : GodsTone.Tier := [.low,.low,.low,.low,.high]

def preserved : Title → GodsTone.Tier
  | .noble => [.low,.svarita,.low,.low,.low]
  | .king => [.high,.low,.low,.low,.low]

def prior (i : Input) := CompoundPitch.score (site i) .earlier
def special (i : Input) := CompoundPitch.score (site i) .lexical

theorem aligned (i : Input) : GodsTone.Aligned (pair i) := by
  change B132.nuclei ((history i.left).base ++ (history i.left).ending) = 2 ∧
    B132.nuclei i.right.slp = 3
  cases i.left <;> cases i.right <;> decide

theorem background (i : Input) :
    AccentRemainders.compound (GodsTone.background (pair i)) = true ∧
    prior i = GodsTone.last (pair i) ∧ prior i = finalTier := by
  exact ⟨GodsTone.background_valid _ (aligned i),rfl,rfl⟩

-- connects: Panini.Certified.PitchConditions | Panini.Certified.CompoundPitch | special_eq | The first two pitch slots carry the winning lexical contour, including the final svarita of ārya.
theorem special_eq (i : Input) : special i = preserved i.left := by
  change [(lexical i.left).1,(lexical i.left).2,Pitch.low,.low,.low] = _
  rw [lexical_eq]
  cases i.left <;> rfl

/-- Snapshot before n-lopa. Only the lexical n of rājan ends the
nominal pada. Both source slots are outside the inhibition in 8.2.8. -/
def edge : Title → WordEndings.Nominal
  | .noble => {front := [.aa,.p .r,.p .y], last := .p .a,
                furtherMember := true,out := [.aa,.p .r,.p .y]}
  | .king => {front := [.p .r,.aa,.p .j,.p .a],last := .p .n,
               furtherMember := true,out := [.p .r,.aa,.p .j,.p .a]}

def lose (k : Title) :=
  let q := edge k
  WordEndings.dropN q && !WordEndings.preserveN {q with out := q.front ++ [q.last]}

theorem lose_iff (k : Title) : lose k = true ↔ k = .king := by
  simp only [lose,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    WordEndings.exactDropN.iff_spec,WordEndings.exactPreserveN.iff_spec,
    WordEndings.DropNSpec,WordEndings.PreserveNSpec,WordEndings.FinalN]
  cases k <;> decide

def front (k : Title) :=
  let q := edge k
  KinJoin.text (if lose k then q.out else q.front ++ [q.last])

def stem (i : Input) := front i.left ++ i.right.key

def pieces : Title → String
  | .noble => "ārya"
  | .king => "rāja"

theorem front_eq (k : Title) :
    KinJoin.text ((edge k).front ++ [(edge k).last]) = k.key ∧ front k = pieces k := by
  simp only [front,lose_iff]
  cases k <;> decide

inductive Choice where
  | retainFirst | last
  deriving DecidableEq

abbrev Trace := Kind × Choice
abbrev Output := String × GodsTone.Tier

def Domain (i : Input) := Describes i ∨ Depends i

def Allows (i : Input) (t : Trace) (o : Output) :=
  Formed i t.1 ∧ o.1 = pieces i.left ++ i.right.key ∧
    ((t.2 = .last ∧ o.2 = finalTier) ∨
     (t.2 = .retainFirst ∧ Eligible i t.1 ∧ o.2 = preserved i.left))

def run (i : Input) : List (Trace × Output) :=
  match choose i with
  | none => []
  | some k =>
    let plain := ((k,Choice.last),stem i,prior i)
    if retain i then [((k,.retainFirst),stem i,special i),plain] else [plain]

theorem paths (i : Input) (k : Kind) (c : Choice) (s : String) (p : GodsTone.Tier) :
    ((k,c),s,p) ∈ run i ↔
      choose i = some k ∧ s = stem i ∧
        ((c = .last ∧ p = prior i) ∨
          (c = .retainFirst ∧ retain i = true ∧ p = special i)) := by
  unfold run
  cases e : choose i with
  | none => simp
  | some j =>
    by_cases h : retain i = true <;>
      simp [h,or_comm,and_left_comm,and_comm,and_assoc,and_or_left,or_and_right,
        eq_comm (a := j) (b := k)]

-- connects: Panini.Whole.GodsTone | Panini.Certified.CompoundPitch | run_iff | Both lexical proposals compete with the certified compound-final contour only after the two occurrences qualify to form a compound.
-- connects: Panini.Whole.GenitiveJoin | Panini.Certified.CompoundPitch | run_iff | The surviving genitive analysis loses the title option but opens the pratyenas exception.
-- connects: Panini.Certified.WordEndings | Panini.Certified.CompoundPitch | run_iff | Surviving rāja- bears the very same two pitch slots as lexical rājan, independently of which contour wins.
theorem run_iff (i : Input) (t : Trace) (o : Output) : (t,o) ∈ run i ↔ Allows i t o := by
  obtain ⟨k,c⟩ := t
  obtain ⟨s,p⟩ := o
  rw [paths,choose_iff]
  apply and_congr_right
  intro h
  rw [stem,(front_eq _).2,(background i).2.2,special_eq,retain_iff i k h]

theorem progress (i : Input) : Domain i ↔ ∃ t o, Allows i t o := by
  constructor
  · rintro (h|h)
    · exact ⟨(.description,.last),(_,finalTier),h,rfl,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨(.dependent,.last),(_,finalTier),h,rfl,.inl ⟨rfl,rfl⟩⟩
  · rintro ⟨⟨k,c⟩,o,h⟩
    cases k
    · exact .inl h.1
    · exact .inr h.1

def grammar : Pass Input Trace Output := ⟨Domain,Allows,run,run_iff,progress⟩

/-- One genitive proposal and one ordered modifier test, then three
finite accent probes. All searches are structural on finite lists.
There is a single selected analysis and no feedback after n-loss. -/
theorem bounded (i : Input) : (run i).length ≤ 2 ∧ (grammar.outputs i).Nodup := by
  change _ ∧ ((run i).map Prod.snd).Nodup
  have d : special i ≠ prior i := by
    rw [special_eq,(background i).2.2]
    cases i.left <;> decide
  unfold run
  cases choose i with
  | none => simp
  | some k =>
    by_cases e : retain i = true <;> simp [e,d]

/-- Observing the retained tone identifies the underlying relation
even when neither the original case nor the nominal n survives. -/
theorem inverse (i : Input) :
    (stem i,preserved i.left) ∈ grammar.outputs i ↔
      (Describes i ∧ i.right ≠ .rival) ∨
      (Depends i ∧ i.left = .king ∧ i.right = .rival) := by
  have d : preserved i.left ≠ finalTier := by cases i.left <;> decide
  have which : (i.right = .brahmin ∨ i.right = .youth) ↔ i.right ≠ .rival := by
    cases i.right <;> simp
  rw [Pass.realizes]
  change (∃ t, Allows i t (stem i,preserved i.left)) ↔ _
  constructor
  · rintro ⟨⟨k,c⟩,f,_,⟨_,p⟩|⟨_,e,_⟩⟩
    · exact (d p).elim
    · change Eligible i k at e
      cases k with
      | description => exact .inl ⟨f,which.mp (e.resolve_right (by simp)).2⟩
      | dependent => exact .inr ⟨f,(e.resolve_left (by simp)).2⟩
  · have s : stem i = pieces i.left ++ i.right.key := by rw [stem,(front_eq _).2]
    rintro (⟨d₁,d₂⟩|⟨d₁,d₂⟩)
    · exact ⟨(.description,.retainFirst),d₁,s,.inr ⟨rfl,.inl ⟨rfl,which.mpr d₂⟩,rfl⟩⟩
    · exact ⟨(.dependent,.retainFirst),d₁,s,.inr ⟨rfl,.inr ⟨rfl,d₂⟩,rfl⟩⟩

section Examples

def describing (k : Title) (h : Head) : Input :=
  ⟨k,h,⟨10,7,1,6,.nom,[1,2]⟩,⟨20,7,1,9,.nom,[1,3]⟩,[(10,20)]⟩

def dependent (k : Title) (h : Head) : Input :=
  let i := describing k h
  {i with x := {i.x with ref := 2,slot := .gen}}

theorem king_contrast :
    grammar.outputs (describing .king .youth) =
      [("rājakumāra",[.high,.low,.low,.low,.low]),("rājakumāra",finalTier)] ∧
    grammar.outputs (dependent .king .youth) = [("rājakumāra",finalTier)] ∧
    grammar.outputs (describing .king .rival) = [("rājapratyenas",finalTier)] ∧
    grammar.outputs (dependent .king .rival) =
      [("rājapratyenas",[.high,.low,.low,.low,.low]),("rājapratyenas",finalTier)] := by
  decide

theorem noble_contrast :
    grammar.outputs (describing .noble .brahmin) =
      [("āryabrāhmaṇa",[.low,.svarita,.low,.low,.low]),("āryabrāhmaṇa",finalTier)] ∧
    grammar.outputs (dependent .noble .brahmin) = [("āryabrāhmaṇa",finalTier)] := by
  decide

theorem priority_control :
    let x := describing .king .youth
    let y := {x with x := {x.x with slot := .gen},y := {x.y with slot := .gen}}
    GenitiveJoin.general (gen y) = true ∧ GenitiveJoin.bar (gen y) = true ∧
      run y = run x := by decide

theorem controls :
    let a := describing .king .youth
    let b := dependent .king .rival
    run {a with y := {a.y with possible := [1]}} = [] ∧
    run {a with y := {a.y with ground := 6}} = [] ∧
    run {a with x := {a.x with slot := .gen}} = [] ∧
    run {b with links := [(10,21)]} = [] ∧
    run {b with x := {b.x with ref := 1}} = [] ∧
    run {b with left := .noble} = [] := by
  repeat' apply And.intro
  all_goals rfl

end Examples
end Panini.Whole.GoldTone
