import Std

/-!
# Aṣṭādhyāyī 6.2.58–77 — accent of the first member

Readings and contrasts follow the Kāśikāvṛtti and Nyāsa at each number,
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.58.htm
through https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.77.htm
(replace the final number for each entry). In particular see the Nyāsa on
6.2.59 for the carry-over of rājan alone, 6.2.67 for the exception to
6.2.66, and 6.2.75 for appointment versus active attention to a duty.

This is a local evaluator on analyzed binary compounds. Inputs give the
pre-sandhi first stem in IAST, a lexical or morphological analysis of the
second member, the relation and one contextual reading. The small lexicon
uses representative artisan, worker, lineage, student and food terms from
the commentary. The named constructors take precedence over the catch-all
when encoding a stem. The readings are disjoint for this experiment. We
do not settle conflicts between multiple readings, infer roles from text,
derive affixes or account for vowel fusion. The caller supplies the accent
otherwise available, so a failed local guard says nothing about other rules.
Only the designated accent is tracked, without dependent pitch realization.
-/

namespace Panini.Batch.B137

inductive Tone where
  | udatta | svarita
  deriving DecidableEq, Repr

/-- A zero-based position in a member with n+1 vowels. -/
structure Stress (n : Nat) where
  vowel : Fin (n + 1)
  tone : Tone
  deriving DecidableEq, Repr

inductive Accent (n m : Nat) where
  | first (a : Stress n)
  | second (b : Stress m)
  deriving DecidableEq, Repr

inductive Policy where
  | defer | optionalRetention | optionalInitial | initial
  deriving DecidableEq, Repr

/-- Alternatives are listed in rule-first order, allowing coincident readings. -/
def realize {n m : Nat} (p : Policy) (lexical : Stress n)
    (fallback : Accent n m) : List (Accent n m) :=
  match p with
  | .defer => [fallback]
  | .optionalRetention => [.first lexical, fallback]
  | .optionalInitial => [.first ⟨0, .udatta⟩, fallback]
  | .initial => [.first ⟨0, .udatta⟩]

inductive Link where
  | apposition | accusative | dative | genitive | locative | other
  deriving DecidableEq, Repr

/-- The aka class includes feminine realizations in -ikā in the play examples. -/
inductive Affix where
  | kta | aka | aN | other
  deriving DecidableEq, Repr

inductive Head where
  | brahmana | kumara | pratyenas | napita | kulala | harana
  | ballava | maninda | samkhya | adhyaksa
  | vatsya | sausruta | carayaniya | paniniya | manava
  | maireya | go | bidala | simha | saindhava
  | derived (root : String) (affix : Affix)
  | other (stem : String)
  deriving DecidableEq, Repr

inductive Region where
  | eastern | northern | other
  deriving DecidableEq, Repr

inductive Reading where
  | ordinary | praise | repetition
  | payment (customary recipient : Bool)
  | reproach | ingredient | intendedFor | comparison
  | livelihood | play (region : Region) | appointed | craftsman | name
  deriving DecidableEq, Repr

def retainIf (b : Bool) : Policy :=
  if b then .optionalRetention else .defer

def initialIf (b : Bool) : Policy :=
  if b then .initial else .defer

def Head.hasAffix (a : Affix) : Head → Bool
  | .derived _ b => b == a
  | _ => false

def Head.nonKrAn : Head → Bool
  | .derived root a => a == .aN && root != "kṛ"
  | _ => false

/-- In the work senses of the four lexical entries, the last is also yukta. -/
def Head.attentive : Head → Bool
  | .ballava | .maninda | .samkhya | .adhyaksa => true
  | _ => false

def nominal (f : String) (h : Head) (r : Link) (praise : Bool) : Policy :=
  match h with
  | .brahmana | .kumara =>
    retainIf ((f == "ārya" || f == "rājan") && r == .apposition)
  | .pratyenas => retainIf (f == "rājan" && r == .genitive)
  | .napita | .kulala =>
    if f == "pāpa" && r == .apposition then .optionalInitial
    else retainIf ((f == "grāma" && r == .genitive) ||
            (f == "rājan" && praise && (r == .apposition || r == .genitive)))
  | _ =>
    if h == .adhyaksa then .optionalInitial else initialIf h.attentive

/-- The two payment flags concern the second member's customary status
and the first member's role as receiver, respectively. -/
def classify (f : String) (h : Head) (r : Link) (s : Reading) : Policy :=
  match s with
  | .ordinary => nominal f h r false
  | .praise => nominal f h r true
  | .repetition =>
    retainIf ((f == "nitya" || f == "satata") && r == .accusative && h.hasAffix .kta)
  | .payment customary recipient =>
    initialIf (customary && (r == .locative || recipient) && h != .harana)
  | .reproach =>
    initialIf ([Head.vatsya, .sausruta, .carayaniya, .paniniya, .manava, .brahmana].contains h)
  | .ingredient => initialIf (h == .maireya && (f == "guḍa" || f == "madhu"))
  | .intendedFor => initialIf (r == .dative && ["bhikṣā", "śrāṇā", "bhājī"].contains f)
  | .comparison => initialIf (h == .go || h == .bidala || h == .simha || h == .saindhava)
  | .livelihood => initialIf (h.hasAffix .aka)
  | .play region => initialIf (region == .eastern && h.hasAffix .aka)
  | .appointed => initialIf (h.hasAffix .aN)
  | .craftsman | .name => initialIf h.nonKrAn

@[simp] theorem initialIf_iff (b : Bool) : initialIf b = .initial ↔ b = true := by
  cases b <;> decide

@[simp] theorem retainIf_iff (b : Bool) :
    retainIf b = .optionalRetention ↔ b = true := by
  cases b <;> decide

-- coverage: 6.2.58 | aryaPair | Both appositional heads preserve final svarita as an option, with genitive and other-head controls.
theorem aryaPair {m : Nat} (b : Stress m) :
    let a : Stress 1 := ⟨1, .svarita⟩
    realize (classify "ārya" .brahmana .apposition .ordinary) a (.second b) =
        [.first a, .second b] ∧
    realize (classify "ārya" .kumara .apposition .ordinary) a (.second b) =
        [.first a, .second b] ∧
    classify "ārya" .brahmana .genitive .ordinary = .defer ∧
    classify "ārya" (.other "kṣatriya") .apposition .ordinary = .defer :=
  ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 6.2.59 | rajanPair | Both heads admit the lexical accent of rajan exactly in apposition on ordinary readings.
theorem rajanPair (r : Link) :
    (classify "rājan" .brahmana r .ordinary = .optionalRetention ↔ r = .apposition) ∧
    (classify "rājan" .kumara r .ordinary = .optionalRetention ↔ r = .apposition) := by
  cases r <;> decide

-- coverage: 6.2.60 | pratyenasScope | The genitive and rajan are jointly necessary and sufficient before pratyenas in ordinary readings.
theorem pratyenasScope (f : String) (r : Link) :
    classify f .pratyenas r .ordinary = .optionalRetention ↔
    f = "rājan" ∧ r = .genitive := by
  simp [classify, nominal]

-- coverage: 6.2.61 | repeatedKta | Accusative nitya or satata with kta on the repetition reading, for any analyzed root.
theorem repeatedKta (f root : String) (r : Link) (a : Affix) :
    classify f (.derived root a) r .repetition = .optionalRetention ↔
    (f = "nitya" ∨ f = "satata") ∧ r = .accusative ∧ a = .kta := by
  simp [classify, Head.hasAffix, and_assoc]

-- coverage: 6.2.62 | villageArtisans | Optional retention in grama plus barber or potter, with lexical contrasts.
theorem villageArtisans :
    classify "grāma" .napita .genitive .ordinary = .optionalRetention ∧
    classify "grāma" .kulala .genitive .ordinary = .optionalRetention ∧
    classify "grāma" (.other "rathyā") .genitive .ordinary = .defer ∧
    classify "parama" .napita .apposition .ordinary = .defer := by decide

-- coverage: 6.2.63 | kingArtisanPraise | Praiseful royal barber or potter in apposition or genitive, with ordinary reading excluded.
theorem kingArtisanPraise (r : Link) :
    (classify "rājan" .napita r .praise = .optionalRetention ↔
      r = .apposition ∨ r = .genitive) ∧
    (classify "rājan" .kulala r .praise = .optionalRetention ↔
      r = .apposition ∨ r = .genitive) ∧
    classify "rājan" .napita r .ordinary = .defer := by
  cases r <;> decide

-- coverage: 6.2.64 | initialOnly | In this section only the mandatory initial policy forces a singleton first-vowel udatta against a second-member alternative.
theorem initialOnly {n m : Nat} (lexical : Stress n) (b : Stress m) (p : Policy) :
    realize p lexical (.second b) = [.first ⟨0, .udatta⟩] ↔ p = .initial := by
  cases p <;> simp [realize]

/-- The two optional operations can agree in their output even though
they have different conditions. A lexical initial udātta is exactly that case. -/
theorem optionalAgreement {n m : Nat} (a : Stress n) (fallback : Accent n m) :
    realize .optionalRetention a fallback = realize .optionalInitial a fallback ↔
    a = ⟨0, .udatta⟩ := by
  simp [realize]

-- coverage: 6.2.65 | customaryDues | Customary payment with either a locative or a receiver, excluding harana in both branches.
theorem customaryDues (f : String) (h : Head) (r : Link) (due receiver : Bool) :
    classify f h r (.payment due receiver) = .initial ↔
    due = true ∧ (r = .locative ∨ receiver = true) ∧ h ≠ .harana := by
  simp [classify, and_assoc]

/-- An end-to-end check on arbitrary word lengths, including both routes
to the initial accent and the exception after a receiver. -/
theorem paymentRealizations {n m : Nat} (a : Stress n) (b : Stress m) :
    realize (classify "stūpa" (.other "śāṇa") .locative (.payment true false)) a (.second b) =
      [.first ⟨0, .udatta⟩] ∧
    realize (classify "yājñika" (.other "aśva") .genitive (.payment true true)) a (.second b) =
      [.first ⟨0, .udatta⟩] ∧
    realize (classify "vāḍava" .harana .genitive (.payment true true)) a (.second b) =
      [.second b] ∧
    realize (classify "karmakara" (.other "vardhitaka") .genitive (.payment false true))
      a (.second b) = [.second b] :=
  ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 6.2.66 | attentiveWorkers | Three lexical duty terms in their attentive senses force first-member initial accent.
theorem attentiveWorkers (f : String) (r : Link) :
    classify f .ballava r .ordinary = .initial ∧
    classify f .maninda r .ordinary = .initial ∧
    classify f .samkhya r .ordinary = .initial :=
  ⟨rfl, rfl, rfl⟩

-- coverage: 6.2.67 | superintendentException | Adhyaksa overrides the mandatory duty accent and allows the supplied default.
theorem superintendentException {n m : Nat} (f : String) (r : Link)
    (a : Stress n) (b : Stress m) :
    Head.adhyaksa.attentive = true ∧
    realize (classify f .adhyaksa r .ordinary) a (.second b) =
      [.first ⟨0, .udatta⟩, .second b] :=
  ⟨rfl, rfl⟩

-- coverage: 6.2.68 | papaArtisans | Optional initial udatta with papa and barber or potter only in apposition.
theorem papaArtisans (r : Link) :
    (classify "pāpa" .napita r .ordinary = .optionalInitial ↔ r = .apposition) ∧
    (classify "pāpa" .kulala r .ordinary = .optionalInitial ↔ r = .apposition) := by
  cases r <;> decide

-- coverage: 6.2.69 | reproachExamples | Reproach examples for lineage, pupil, manava and brahmana with lexical and semantic controls.
theorem reproachExamples :
    classify "jaṅghā" .vatsya .other .reproach = .initial ∧
    classify "odana" .paniniya .other .reproach = .initial ∧
    classify "bhikṣā" .manava .other .reproach = .initial ∧
    classify "dāsī" .brahmana .other .reproach = .initial ∧
    classify "dāsī" (.other "śrotriya") .other .reproach = .defer ∧
    classify "mahā" .brahmana .apposition .ordinary = .defer := by decide

-- coverage: 6.2.70 | maireyaIngredients | Guda and madhu as ingredients activate the rule only before maireya.
theorem maireyaIngredients (f : String) (h : Head) (r : Link) :
    classify f h r .ingredient = .initial ↔
    h = .maireya ∧ (f = "guḍa" ∨ f = "madhu") := by
  simp [classify]

-- coverage: 6.2.71 | foodPurpose | Three food names in dative purpose compounds versus an activity or an unrelated head sense.
theorem foodPurpose :
    classify "bhikṣā" (.other "kaṃsa") .dative .intendedFor = .initial ∧
    classify "śrāṇā" (.other "kaṃsa") .dative .intendedFor = .initial ∧
    classify "bhājī" (.other "kaṃsa") .dative .intendedFor = .initial ∧
    classify "samāśa" (.other "śāli") .dative .intendedFor = .defer ∧
    classify "bhikṣā" (.other "priya") .other .ordinary = .defer := by decide

-- coverage: 6.2.72 | comparisonHeads | In comparison readings the four heads are an exact list, with a non-comparative lion control.
theorem comparisonHeads (f : String) (h : Head) (r : Link) :
    (classify f h r .comparison = .initial ↔
      h = .go ∨ h = .bidala ∨ h = .simha ∨ h = .saindhava) ∧
    classify "parama" .simha .apposition .ordinary = .defer := by
  constructor
  · simp [classify, or_assoc]
  · rfl

-- coverage: 6.2.73 | livelihoodAffix | In a livelihood analysis aka is necessary and sufficient, including after kr.
theorem livelihoodAffix (f root : String) (a : Affix) (r : Link) :
    classify f (.derived root a) r .livelihood = .initial ↔ a = .aka := by
  simp [classify, Head.hasAffix]

-- coverage: 6.2.74 | regionalPlay | Play requires both eastern provenance and aka, including the feminine subclass.
theorem regionalPlay (f root : String) (a : Affix) (r : Link) (region : Region) :
    classify f (.derived root a) r (.play region) = .initial ↔
    region = .eastern ∧ a = .aka := by
  simp [classify, Head.hasAffix]

-- coverage: 6.2.75 | appointedAn | A designated office requires an aN derivative, independently of the lexical duty list.
theorem appointedAn (f root : String) (a : Affix) (r : Link) :
    classify f (.derived root a) r .appointed = .initial ↔ a = .aN := by
  simp [classify, Head.hasAffix]

-- coverage: 6.2.76 | artisanExclusion | The artisan reading requires aN and excludes the root kr.
theorem artisanExclusion (f root : String) (a : Affix) (r : Link) :
    classify f (.derived root a) r .craftsman = .initial ↔
    a = .aN ∧ root ≠ "kṛ" := by
  simp [classify, Head.nonKrAn]

-- coverage: 6.2.77 | namedExclusion | Naming inherits the artisan affix and root restriction, even without an artisan referent.
theorem namedExclusion (f root : String) (a : Affix) (r : Link) :
    classify f (.derived root a) r .name = .initial ↔
    a = .aN ∧ root ≠ "kṛ" :=
  artisanExclusion f root a r

/-- Cross-check that changing only the interpretation can change the result.
The test for kṛ in the last two rules does not leak into the livelihood rule. -/
theorem derivativeContrasts :
    classify "chatra" (.derived "dhṛ" .aN) .other .appointed = .initial ∧
    classify "kāṇḍa" (.derived "lū" .aN) .other .ordinary = .defer ∧
    classify "tantu" (.derived "ve" .aN) .other .craftsman = .initial ∧
    classify "tantu" (.derived "ve" .aN) .other .name = .initial ∧
    classify "ratha" (.derived "kṛ" .aN) .other .name = .defer ∧
    classify "kumbha" (.derived "kṛ" .aN) .other .craftsman = .defer ∧
    classify "ramaṇīya" (.derived "kṛ" .aka) .genitive .livelihood = .initial ∧
    classify "ramaṇīya" (.derived "kṛ" .aka) .genitive .ordinary = .defer := by decide

end Panini.Batch.B137
