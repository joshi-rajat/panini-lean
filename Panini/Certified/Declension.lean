import Panini.RuleExact
import Panini.Batch.B160
import Panini.Batch.B161

/-!
# Replacement of an immediately following affix

Each query describes an aṅga and a **live** affix in the grammatical
analysis at the substitution step. A suP already lost inside a compound
by 2.4.71 supplies no such site. Case and number identify a slot, including
the first case used in address. Nothing here decides whether the input
lexeme has that use. The replacement includes its technical identity.
Subsequent stem edits, accent and sentence sandhi are separate operations.

Numbering follows tools/sutras.tsv. Unless otherwise indicated the
interpretation is the Kāśikā at
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
-/

namespace Panini.Certified.Declension
open Batch
open B161 (Case Count)

/-! ## The two personal pronouns

Input is the grammatical identity of the support at this step. It is
independent of its current spelling and of number, e.g. an internal
insertion need not destroy its lexical identity. None covers all other
supports. The output records scope of substitution, technical name and
segments immediately after replacing the suffix, before junction with
the stem. The prospective s of sām belongs to the replaced span.

The algorithm looks up a suP by slot, computes the shared prioritized
edit in B161 and applies it. In particular it does not decide a bhyas
edit from its letters alone. The tests below ask which operation accounts
for the proposal. The specifications instead characterize case regions.
-/
namespace Personal

inductive Span where
  | entire | leading | withSut
  deriving DecidableEq, Repr

structure Change where
  span : Span
  name : String
  result : String
  deriving DecidableEq, Repr

structure Query where
  head : Option B161.Personal
  c : Case
  n : Count
  proposal : Change
  deriving Repr

inductive Op where
  | ash | am | nasal | bhyam | pluralAt | singularAt | akam
  deriving DecidableEq

def edit (head : Option B161.Personal) (c : Case) (n : Count) :
    Option (Op × Change) := do
  let e ← B161.pronounEdit head c n
  let src := B161.source c n
  match e with
  | .initial x =>
    guard (src = .shas)
    return (.nasal, ⟨.leading, String.singleton x, e.applyTo "as"⟩)
  | .whole s =>
    let t ← match s with
      | "a" => some Op.ash
      | "am" => some .am
      | "bhyam" => some .bhyam
      | "at" => some (if src = .bhyas then .pluralAt else .singularAt)
      | "ākam" => some .akam
      | _ => none
    let name := if t = .ash then "aś" else s
    let range := if src = .Am then Span.withSut else .entire
    return (t, ⟨range, name, e.applyTo (if range = .withSut then "sām" else "")⟩)

def run (o : Op) (q : Query) : Bool :=
  decide (edit q.head q.c q.n = some (o,q.proposal))

def pair (q : Query) : Prop := q.head = some .asmad ∨ q.head = some .yusmad

/-- The seven domains are expressed directly in terms of grammatical
case and number. In particular the two occurrences of bhyas fall in
different domains. -/
def Region (o : Op) (c : Case) (n : Count) : Prop :=
  match o with
  | .ash => c = .gen ∧ n = .sg
  | .am => c = .nom ∨ (c = .acc ∧ n ≠ .pl) ∨ (c = .dat ∧ n = .sg)
  | .nasal => c = .acc ∧ n = .pl
  | .bhyam => c = .dat ∧ n = .pl
  | .pluralAt => c = .abl ∧ n = .pl
  | .singularAt => c = .abl ∧ n = .sg
  | .akam => c = .gen ∧ n = .pl

instance (o : Op) (c : Case) (n : Count) : Decidable (Region o c n) := by
  cases o <;> unfold Region <;> infer_instance

def replacement : Op → Change
  | .ash => ⟨.entire,"aś","a"⟩
  | .am => ⟨.entire,"am","am"⟩
  | .nasal => ⟨.leading,"n","ns"⟩
  | .bhyam => ⟨.entire,"bhyam","bhyam"⟩
  | .pluralAt | .singularAt => ⟨.entire,"at","at"⟩
  | .akam => ⟨.withSut,"ākam","ākam"⟩

def spec (o : Op) (q : Query) : Prop :=
  pair q ∧ Region o q.c q.n ∧ q.proposal = replacement o

private theorem domains (h : Option B161.Personal) (c : Case) (n : Count) (o : Op) :
    (edit h c n).map Prod.fst = some o ↔ h.isSome ∧ Region o c n := by
  cases h with
  | none => simp [edit,B161.pronounEdit]
  | some p =>
    change (edit (some .asmad) c n).map Prod.fst = some o ↔ true = true ∧ Region o c n
    cases c <;> cases n <;> cases o <;> decide +kernel

private theorem shape (h : Option B161.Personal) (c : Case) (n : Count) :
    (edit h c n).map Prod.snd = (edit h c n).map (replacement ∘ Prod.fst) := by
  cases h with
  | none => rfl
  | some p =>
    change (edit (some .asmad) c n).map Prod.snd =
      (edit (some .asmad) c n).map (replacement ∘ Prod.fst)
    cases c <;> cases n <;> decide +kernel

theorem correspondence (o : Op) (q : Query) : run o q = true ↔ spec o q := by
  have hp : pair q ↔ q.head.isSome := by
    unfold pair
    cases q.head with
    | none => decide
    | some p => cases p <;> decide
  rw [run, decide_eq_true_eq, spec, hp, ← and_assoc, ← domains]
  have hs := shape q.head q.c q.n
  cases he : edit q.head q.c q.n with
  | none => simp
  | some x =>
    rcases x with ⟨a,b⟩
    rw [he] at hs
    have hs := Option.some.inj (show some b = some (replacement a) from hs)
    subst b
    change some (a, replacement a) = some (o, q.proposal) ↔ some a = some o ∧ _
    simp only [Option.some.injEq, Prod.mk.injEq]
    by_cases ho : a = o
    · simp [ho, eq_comm]
    · simp [ho]

end Personal

section
open Personal

-- coverage: 7.1.27 | wholeGenitive | Whole replacement by aś of the genitive singular of either personal pronoun, leaving a.
-- reading: 7.1.27 | wholeGenitive | Kāśikā interprets ś as requiring replacement of the whole ṅas | Identity of the support and live suP slot before stem sandhi | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem wholeGenitive : RuleExact "7.1.27" (run .ash) (spec .ash) := by
  exact ⟨correspondence _,⟨⟨some .asmad,.gen,.sg,⟨.entire,"aś","a"⟩⟩,by decide⟩,
    ⟨⟨some .yusmad,.gen,.sg,⟨.leading,"a","as"⟩⟩,by decide⟩⟩


-- coverage: 7.1.28 | firstTwo | Am replaces ṅe and the first two cases of the pair except for the following śas exception.
-- reading: 7.1.28 | firstTwo | Kāśikā takes the first two as prathamā and dvitīyā, with 7.1.29 overriding the accusative plural | Grammatical pronoun identity and live suP slot | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem firstTwo : RuleExact "7.1.28" (run .am) (spec .am) := by
  exact ⟨correspondence _,⟨⟨some .yusmad,.dat,.sg,⟨.entire,"am","am"⟩⟩,by decide⟩,
    ⟨⟨some .asmad,.acc,.pl,⟨.entire,"am","am"⟩⟩,by decide⟩⟩

-- coverage: 7.1.29 | leadingN | For the personal pair the initial of the residue as of śas is replaced by n, leaving ns.
-- reading: 7.1.29 | leadingN | Nyāsa invokes 1.1.53 and retains s here until cluster simplification | Live suP after marker deletion, before final cluster rules, gender independent | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.29.htm
theorem leadingN : RuleExact "7.1.29" (run .nasal) (spec .nasal) := by
  exact ⟨correspondence _,⟨⟨some .asmad,.acc,.pl,⟨.leading,"n","ns"⟩⟩,by decide⟩,
    ⟨⟨some .asmad,.acc,.pl,⟨.entire,"n","n"⟩⟩,by decide⟩⟩

-- coverage: 7.1.30 | bhyam | The bhyas of the personal pair gives bhyam in the dative after accounting for the ablative exception.
-- reading: 7.1.30 | bhyam | Kāśikā main reading bhyam, excluding the alternate abhyam and giving 7.1.31 priority | Pronoun identity and case of the homonymous plural affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem bhyam : RuleExact "7.1.30" (run .bhyam) (spec .bhyam) := by
  exact ⟨correspondence _,⟨⟨some .yusmad,.dat,.pl,⟨.entire,"bhyam","bhyam"⟩⟩,by decide⟩,
    ⟨⟨some .yusmad,.abl,.pl,⟨.entire,"bhyam","bhyam"⟩⟩,by decide⟩⟩

-- coverage: 7.1.31 | ablativePlural | Only the ablative bhyas of yuṣmad and asmad gives at under the plural rule.
-- reading: 7.1.31 | ablativePlural | Kāśikā carries bhyas into the fifth-case restriction | Pronoun identity and lexical case, before final stop voicing | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem ablativePlural : RuleExact "7.1.31" (run .pluralAt) (spec .pluralAt) := by
  exact ⟨correspondence _,⟨⟨some .asmad,.abl,.pl,⟨.entire,"at","at"⟩⟩,by decide⟩,
    ⟨⟨some .asmad,.dat,.pl,⟨.entire,"at","at"⟩⟩,by decide⟩⟩

-- coverage: 7.1.32 | ablativeSingular | The at extension to the singular in the personal ablative leaves dual bhyām outside.
-- reading: 7.1.32 | ablativeSingular | Kāśikā carries the two pronouns and fifth case into the singular | Live slot and grammatical pronoun identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem ablativeSingular : RuleExact "7.1.32" (run .singularAt) (spec .singularAt) := by
  exact ⟨correspondence _,⟨⟨some .yusmad,.abl,.sg,⟨.entire,"at","at"⟩⟩,by decide⟩,
    ⟨⟨some .yusmad,.abl,.du,⟨.entire,"at","at"⟩⟩,by decide⟩⟩

-- coverage: 7.1.33 | absorbSut | Genitive plural of the two pronouns receives ākam spanning the prospective s of sām.
-- reading: 7.1.33 | absorbSut | Kāśikā includes a future suṭ in the replaced expression, hence no initial s remains | Live genitive plural identified by case and number, before stem contraction | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.33.htm
theorem absorbSut : RuleExact "7.1.33" (run .akam) (spec .akam) := by
  exact ⟨correspondence _,⟨⟨some .asmad,.gen,.pl,⟨.withSut,"ākam","ākam"⟩⟩,by decide⟩,
    ⟨⟨some .asmad,.gen,.pl,⟨.entire,"ākam","ākam"⟩⟩,by decide⟩⟩

end

/-! ## The short-a heading

An aṅga is represented in unaccented IAST, one character for the
relevant final vowel. A sarvanāman designation is the outcome of the
earlier designation rules in *this* use and case. Its argument specifies
the lexical head, so the test for the nine does not search a compound
for a substring. Ordinary designation is represented by none.

Distinguish the effects of 7.1.15 and 7.1.16. The former supplies the
special substitutes even in the nine. The latter is the option relation
on just the nine, containing both the special path and its alternative.
On its ordinary branch ṅasi receives āt while ṅi simply survives.
-/
namespace ShortA

open B160 (Ending)

structure Query where
  base : List Char
  sarva : Option (List Char)
  c : Case
  n : Count
  proposal : Ending

def short (q : Query) : Prop := ∃ pre, q.base = pre ++ ['a']

def pronoun (q : Query) : Prop := ∃ name, q.sarva = some name

def nine (q : Query) : Prop :=
  ∃ name, q.sarva = some name ∧
    (name = "pūrva".data ∨ name = "para".data ∨ name = "avara".data ∨
     name = "dakṣiṇa".data ∨ name = "uttara".data ∨ name = "apara".data ∨
     name = "adhara".data ∨ name = "sva".data ∨ name = "antara".data)

def variableHead (q : Query) : Bool :=
  q.sarva.any fun name => name ∈ B160.purvaNine

private theorem nine_iff (q : Query) : variableHead q = true ↔ nine q := by
  unfold variableHead nine
  cases q.sarva <;> simp [B160.purvaNine]

private theorem named_iff (q : Query) : q.sarva.isSome = true ↔ pronoun q := by
  simp [pronoun,Option.isSome_iff_exists]

inductive Op where
  | triple | dative | specialDative | specialPair | optionalPair
  deriving DecidableEq

/-- First classify the live suP. An ordinary substitute is available
in the pronominal ablative only when the optional rule gives it. -/
def choices (q : Query) (o : Op) : List Ending :=
  if q.base.getLast? = some 'a' then
    let p := q.sarva.isSome
    let optional := variableHead q
    match o, B161.source q.c q.n with
    | .triple,.TA => [B160.ordinaryOblique .Ta]
    | .triple,.ngas => [B160.ordinaryOblique .Nas]
    | .triple,.ngasi => if !p || optional then [B160.ordinaryOblique .Nasi] else []
    | .dative,.nge => if p then [] else [B160.ordinaryOblique .Ne]
    | .specialDative,.nge => if p then B160.pronounOblique (q.sarva.getD []) .Ne else []
    | .specialPair,.ngasi => if p then (B160.pronounOblique (q.sarva.getD []) .Nasi).take 1 else []
    | .specialPair,.ngi => if p then (B160.pronounOblique (q.sarva.getD []) .Ni).take 1 else []
    | .optionalPair,.ngasi => if optional then B160.pronounOblique (q.sarva.getD []) .Nasi else []
    | .optionalPair,.ngi => if optional then B160.pronounOblique (q.sarva.getD []) .Ni else []
    | _,_ => []
  else []

def run (o : Op) (q : Query) := decide (q.proposal ∈ choices q o)

def triple (q : Query) : Prop :=
  short q ∧ q.n = .sg ∧
    ((q.c = .ins ∧ q.proposal = .replace "ina") ∨
     (q.c = .abl ∧ (¬pronoun q ∨ nine q) ∧ q.proposal = .replace "āt") ∨
     (q.c = .gen ∧ q.proposal = .replace "sya"))

def dat (q : Query) : Prop :=
  short q ∧ ¬pronoun q ∧ q.c = .dat ∧ q.n = .sg ∧ q.proposal = .replace "ya"

def prDat (q : Query) : Prop :=
  short q ∧ pronoun q ∧ q.c = .dat ∧ q.n = .sg ∧ q.proposal = .replace "smai"

def special (q : Query) : Prop :=
  short q ∧ pronoun q ∧ q.n = .sg ∧
    ((q.c = .abl ∧ q.proposal = .replace "smāt") ∨
     (q.c = .loc ∧ q.proposal = .replace "smin"))

def optional (q : Query) : Prop :=
  short q ∧ nine q ∧ q.n = .sg ∧
    ((q.c = .abl ∧ (q.proposal = .replace "smāt" ∨ q.proposal = .replace "āt")) ∨
     (q.c = .loc ∧ (q.proposal = .replace "smin" ∨ q.proposal = .keep .Ni)))

private theorem short_iff (q : Query) : q.base.getLast? = some 'a' ↔ short q :=
  List.getLast?_eq_some_iff

private theorem liftTest (o : Op) (q : Query) :
    run o q = true ↔ short q ∧ q.proposal ∈
      choices {q with base := ['a']} o := by
  rw [run,decide_eq_true_eq]
  unfold choices
  by_cases h : short q
  · simp only [h,(short_iff q).mpr h,if_true,true_and]
    rfl
  · have hh := mt (short_iff q).mp h
    simp [h,hh]

end ShortA

section
open ShortA

-- coverage: 7.1.12 | orderedObliques | Ṭā, ṅasi and ṅas give ina, āt and sya after short a, respecting the special and optional pronominal ablative.
-- reading: 7.1.12 | orderedObliques | Kāśikā with the short-a restriction and the subsequent exceptions in 7.1.15–16 | Currently visible aṅga, live suP, contextual sarvanāman identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
-- connects: Panini.Batch.B161 | Panini.Batch.B160 | orderedObliques | Fetch the original suffix from case and number and apply the ordered oblique substitutions.
theorem orderedObliques : RuleExact "7.1.12" (run .triple) triple := by
  refine ⟨?_,⟨⟨"vṛkṣa".data,none,.ins,.sg,.replace "ina"⟩,by decide⟩,
    ⟨⟨"sarva".data,some "sarva".data,.abl,.sg,.replace "āt"⟩,by decide⟩⟩
  intro q
  rw [liftTest,triple,← named_iff,← nine_iff]
  rcases q with ⟨b,h,c,n,p⟩
  cases c <;> cases n <;>
    simp [choices,B161.source,B160.ordinaryOblique,variableHead,apply_ite]

-- coverage: 7.1.13 | dativeYa | Exactly the nonsarvanāman short-a dative singular receives ya after the smai exception.
-- reading: 7.1.13 | dativeYa | Kāśikā identifies ṅe as the fourth-case singular and 7.1.14 supersedes this default | Current aṅga, live suP and sarvanāman status before subsequent lengthening | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem dativeYa : RuleExact "7.1.13" (run .dative) dat := by
  refine ⟨?_,⟨⟨"vṛkṣa".data,none,.dat,.sg,.replace "ya"⟩,by decide⟩,
    ⟨⟨"vṛkṣā".data,none,.dat,.sg,.replace "ya"⟩,by decide⟩⟩
  intro q
  rw [liftTest,dat,← named_iff]
  rcases q with ⟨b,h,c,n,p⟩
  cases c <;> cases n <;> simp [choices,B161.source,B160.ordinaryOblique,apply_ite]

-- coverage: 7.1.14 | dativeSmai | All designated sarvanāman bases ending in short a take smai for ṅe.
-- reading: 7.1.14 | dativeSmai | Kāśikā retains the vowel condition and gives smai in place of ya, including pūrvādi | Current aṅga, contextual designation and suP slot | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem dativeSmai : RuleExact "7.1.14" (run .specialDative) prDat := by
  refine ⟨?_,⟨⟨"pūrva".data,some "pūrva".data,.dat,.sg,.replace "smai"⟩,by decide⟩,
    ⟨⟨"bhavat".data,some "bhavat".data,.dat,.sg,.replace "smai"⟩,by decide⟩⟩
  intro q
  rw [liftTest,prDat,← named_iff]
  rcases q with ⟨b,h,c,n,p⟩
  cases c <;> cases n <;> simp [choices,B161.source,B160.pronounOblique,apply_ite]

-- coverage: 7.1.15 | specialPair | Smāt and smin are the pronominal substitutes for short-a ablative and locative singular, respectively.
-- reading: 7.1.15 | specialPair | Kāśikā gives both special replacements, available also when optional under the next rule | Current aṅga, sarvanāman status and live suP slot | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem specialPair : RuleExact "7.1.15" (run .specialPair) special := by
  refine ⟨?_,⟨⟨"sarva".data,some "sarva".data,.abl,.sg,.replace "smāt"⟩,by decide⟩,
    ⟨⟨"sarva".data,some "sarva".data,.loc,.sg,.replace "smāt"⟩,by decide⟩⟩
  intro q
  rw [liftTest,special,← named_iff]
  rcases q with ⟨b,h,c,n,p⟩
  cases c <;> cases n <;> simp [choices,B161.source,B160.pronounOblique,apply_ite]
  all_goals split <;> simp

-- coverage: 7.1.16 | nineAlternatives | Only the nine named short-a pronoun heads allow both smāt and āt or both smin and retained ṅi.
-- reading: 7.1.16 | nineAlternatives | Kāśikā includes sva and antara after the seven relative names and excludes tyad and following items | Grammatical head under sarvanāman designation in this use, current aṅga and live slot | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.16.htm
theorem nineAlternatives : RuleExact "7.1.16" (run .optionalPair) ShortA.optional := by
  refine ⟨?_,⟨⟨"antara".data,some "antara".data,.loc,.sg,.keep .Ni⟩,by decide⟩,
    ⟨⟨"antara".data,none,.loc,.sg,.replace "smin"⟩,by decide⟩⟩
  intro q
  rw [liftTest,ShortA.optional,← nine_iff]
  rcases q with ⟨b,h,c,n,p⟩
  cases c <;> cases n <;> simp [choices,B161.source,variableHead]
  all_goals cases h <;> simp [B160.pronounOblique,B160.ordinaryOblique,apply_ite]
  all_goals split <;> simp_all

end

/-! ## Direct inflection

The execution test starts with a named suP and retains its distinction
from homographic non-inflectional suffixes. The specification identifies
the relevant case/number coordinates. The result still contains markers,
e.g. long śī and short śi are distinct, as are luk and a substitution.
-/
section Direct

inductive Site where
  | both (n : Count)
  | nominativePlural

def hit (s : Site) (x : B161.Sup) : Bool :=
  match s,x with
  | .both .sg,.su | .both .sg,.am | .both .du,.au | .both .du,.auT
  | .both .pl,.jas | .both .pl,.shas | .nominativePlural,.jas => true
  | _,_ => false

def Slot (s : Site) (c : Case) (n : Count) : Prop :=
  match s with
  | .both m => (c = .nom ∨ c = .acc) ∧ n = m
  | .nominativePlural => c = .nom ∧ n = .pl

theorem hit_iff (s : Site) (c : Case) (n : Count) :
    hit s (B161.source c n) = true ↔ Slot s c n := by
  cases s with
  | both m => cases m <;> cases c <;> cases n <;> simp [Slot,hit,B161.source]
  | nominativePlural => cases c <;> cases n <;> simp [Slot,hit,B161.source]

structure Request (H : Type) where
  host : H
  c : Case
  n : Count
  proposed : B160.Ending

def run {H : Type} (s : Site) (step : H → Option B160.Ending) (q : Request H) : Bool :=
  hit s (B161.source q.c q.n) && decide (step q.host = some q.proposed)

theorem at_site {H : Type} (s : Site) (step : H → Option B160.Ending) (q : Request H) :
    run s step q = true ↔ Slot s q.c q.n ∧ step q.host = some q.proposed := by
  simp [run,hit_iff]

/-- Āp is the collective designation of these three affixes. We distinguish
its grammatical identity from a lexical long ā. -/
inductive Feminine where
  | tap | dap | cap | other
  deriving DecidableEq

inductive Gender where
  | masculine | feminine | neuter
  deriving DecidableEq

structure Dual where
  stem : List Char
  lastAffix : Feminine
  gender : Gender

def dualAp (b : Dual) : Option B160.Ending :=
  if b.lastAffix != .other && b.stem.getLast? == some 'ā' then
    some (B160.directEnding ⟨b.stem,.feminineAp,false⟩ .nom .du)
  else none

def apSpec (q : Request Dual) : Prop :=
  Slot (.both .du) q.c q.n ∧
    ((q.host.lastAffix = .tap ∨ q.host.lastAffix = .dap ∨ q.host.lastAffix = .cap) ∧
      (∃ xs, q.host.stem = xs ++ ['ā']) ∧ q.proposed = .replace "śī")

-- coverage: 7.1.18 | feminineDual | Both au and auṭ following an āp ending take the long śī substitute.
-- reading: 7.1.18 | feminineDual | Kāśikā reads ṅ in auṅ as a collective indication, including the accusative | Live direct or oblique suP and actual final affix identity with present stem | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.18.htm
theorem feminineDual : RuleExact "7.1.18" (run (.both .du) dualAp) apSpec := by
  refine ⟨?_,⟨⟨⟨"khaṭvā".data,.tap,.feminine⟩,.acc,.du,.replace "śī"⟩,by decide⟩,
    ⟨⟨⟨"viśvapā".data,.other,.masculine⟩,.acc,.du,.replace "śī"⟩,by decide⟩⟩
  intro q
  rw [at_site,apSpec,← List.getLast?_eq_some_iff]
  apply and_congr_right
  intro _
  by_cases h : q.host.stem.getLast? = some 'ā' <;> cases e : q.host.lastAffix <;>
    simp [dualAp,e,B160.directEnding,h]
  all_goals exact eq_comm

def dualNeuter (b : Dual) : Option B160.Ending :=
  if b.gender = .neuter then
    some (B160.directEnding ⟨b.stem,.common,true⟩ .acc .du)
  else none

def neuterSpec (q : Request Dual) : Prop :=
  Slot (.both .du) q.c q.n ∧ (q.host.gender = .neuter ∧ q.proposed = .replace "śī")

-- coverage: 7.1.19 | neuterDual | The long śī replacement of each direct dual extends to every neuter regardless of its final sound.
-- reading: 7.1.19 | neuterDual | Kāśikā carries both dual suP endings forward, with no short-a condition | Grammatical gender and live suP before subsequent stem operations | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem neuterDual : RuleExact "7.1.19" (run (.both .du) dualNeuter) neuterSpec := by
  refine ⟨?_,⟨⟨⟨"dadhi".data,.other,.neuter⟩,.nom,.du,.replace "śī"⟩,by decide⟩,
    ⟨⟨⟨"madhu".data,.other,.neuter⟩,.acc,.du,.replace "śi"⟩,by decide⟩⟩
  intro q
  rw [at_site,neuterSpec]
  by_cases h : q.host.gender = .neuter <;> simp [dualNeuter,h,B160.directEnding,eq_comm]

/-! ### Direct plurals

A compound analysis supplies the final member, its original lexical
citation and whether its numeral sense is principal. Treat numeral
identity as the upstream saṃkhyā designation. In a numeral the underlying
final of 1.1.24 matters, independently of the outcome of 7.2.84.
The taddhita ḍati is a separate case of 1.1.25, excluding kṛt ḍati.

The assignment after ā-substitution and the principal-member
restriction follow the Kāśikā and Nyāsa on 7.1.21–22, including the
priority of 2.4.71 at a genuinely internal compound joint.
-/

inductive FunctionInWord where
  | independent | principal | subordinate
  deriving DecidableEq

inductive Class where
  | other | sarvanaman
  | numeral (citation : List Char) (role : FunctionInWord)
  | dati (role : FunctionInWord)
  deriving DecidableEq

structure Plural where
  current : List Char
  kind : Class
  gender : Gender

def numerical (b : Plural) : Option B160.Ending :=
  match b.kind with
  | .numeral _ .subordinate | .dati .subordinate => none
  | .numeral name _ => B160.numeralPlural b.current (.numeral name)
  | .dati _ => B160.numeralPlural b.current .dati
  | _ => none

def Eight (b : Plural) : Prop :=
  b.current = "aṣṭā".data ∧
    (b.kind = .numeral "aṣṭan".data .independent ∨
     b.kind = .numeral "aṣṭan".data .principal)

def SixClass (b : Plural) : Prop :=
  match b.kind with
  | .dati role => role ≠ .subordinate
  | .numeral x role =>
    role ≠ .subordinate ∧ ((∃ p, x = p ++ ['ṣ']) ∨ (∃ p, x = p ++ ['n']))
  | _ => False

private theorem numerical_iff (b : Plural) :
    (numerical b = some (.replace "auś") ↔ Eight b) ∧
    (numerical b = some .luk ↔ SixClass b ∧ ¬Eight b) ∧
    (numerical b = none ↔ ¬SixClass b) := by
  rcases b with ⟨cur,k,g⟩
  cases k with
  | sarvanaman | other => simp [numerical,Eight,SixClass]
  | dati r => cases r <;> simp [numerical,Eight,SixClass,B160.numeralPlural]
  | numeral name r =>
    have h (c : Char) : (∃ p, name = p ++ [c]) ↔ name.getLast? = some c :=
      List.getLast?_eq_some_iff.symm
    by_cases he : name = "aṣṭan".data
    · subst name
      cases r <;> by_cases hcur : cur = "aṣṭā".data <;>
        simp [numerical,Eight,SixClass,B160.numeralPlural,h,hcur] <;> decide
    · cases r <;> simp [numerical,Eight,SixClass,B160.numeralPlural,he,h]
      all_goals by_cases hx : name.getLast? = some 'ṣ' <;> simp [hx]

def jas (b : Plural) : Option B160.Ending :=
  if b.kind = .sarvanaman ∧ b.gender ≠ .neuter ∧ b.current.getLast? = some 'a' then
    some (B160.directEnding ⟨b.current,.pronoun,false⟩ .nom .pl)
  else none

def pronounJas (q : Request Plural) : Prop :=
  Slot .nominativePlural q.c q.n ∧
    (q.host.kind = .sarvanaman ∧ q.host.gender ≠ .neuter ∧
      (∃ p, q.host.current = p ++ ['a']) ∧ q.proposed = .replace "śī")

-- coverage: 7.1.17 | longShi | Pronominal jas after short a becomes long śī, with neuter śi taking priority.
-- reading: 7.1.17 | longShi | Kāśikā retains short-a and sarvanāman, with the separate neuter plural of 7.1.20 | Contextual designation already decided for jas, present aṅga, gender and slot | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem longShi : RuleExact "7.1.17" (run .nominativePlural jas) pronounJas := by
  refine ⟨?_,⟨⟨⟨"sarva".data,.sarvanaman,.masculine⟩,.nom,.pl,.replace "śī"⟩,by decide⟩,
    ⟨⟨⟨"sarva".data,.sarvanaman,.neuter⟩,.nom,.pl,.replace "śī"⟩,by decide⟩⟩
  intro q
  rw [at_site,pronounJas,← List.getLast?_eq_some_iff]
  apply and_congr_right
  intro _
  unfold jas
  split
  · rename_i h
    simp [B160.directEnding,B160.Kind.pronominal,B160.numeralPlural,h.1,h.2.1,h.2.2]
    exact eq_comm
  · rename_i h
    simp only [reduceCtorEq,false_iff]
    exact fun e => h ⟨e.1,e.2.1,e.2.2.1⟩

def neuterPlural (b : Plural) : Option B160.Ending :=
  if (numerical b).isSome then none
  else if b.gender = .neuter then
    some (B160.directEnding ⟨b.current,.common,true⟩ .acc .pl)
  else none

def shortShiSpec (q : Request Plural) : Prop :=
  Slot (.both .pl) q.c q.n ∧
    (q.host.gender = .neuter ∧ ¬ SixClass q.host ∧ q.proposed = .replace "śi")

-- coverage: 7.1.20 | shortShi | Both neuter direct plurals give short śi outside the principal ṣaṭ exceptions.
-- reading: 7.1.20 | shortShi | Kāśikā restricts śas to the suP partner of jas, resolving 7.1.21–22 before the default | Gender, live suP and lexical analysis of the final member | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem shortShi : RuleExact "7.1.20" (run (.both .pl) neuterPlural) shortShiSpec := by
  refine ⟨?_,⟨⟨⟨"dadhi".data,.other,.neuter⟩,.acc,.pl,.replace "śi"⟩,by decide⟩,
    ⟨⟨⟨"kati".data,.dati .independent,.neuter⟩,.nom,.pl,.replace "śi"⟩,by decide⟩⟩
  intro q
  rw [at_site,shortShiSpec,← (numerical_iff q.host).2.2]
  apply and_congr_right
  intro _
  cases e : numerical q.host <;> by_cases h : q.host.gender = .neuter <;>
    simp [neuterPlural,e,h,B160.directEnding,B160.numeralPlural,eq_comm]

def eight (b : Plural) := (numerical b).filter (· != .luk)
def drop (b : Plural) := (numerical b).filter (· == .luk)

def eightSpec (q : Request Plural) : Prop :=
  Slot (.both .pl) q.c q.n ∧ (Eight q.host ∧ q.proposed = .replace "auś")

def dropSpec (q : Request Plural) : Prop :=
  Slot (.both .pl) q.c q.n ∧ ((SixClass q.host ∧ ¬Eight q.host) ∧ q.proposed = .luk)

private theorem numerical_range (b : Plural) :
    numerical b = some (.replace "auś") ∨ numerical b = some .luk ∨ numerical b = none := by
  rcases numerical_iff b with ⟨ha,hl,hn⟩
  rw [ha,hl,hn]
  by_cases h : Eight b <;> by_cases hs : SixClass b <;> simp [h,hs]

-- coverage: 7.1.21 | eightLong | The ā form of principal aṣṭan, including compounds ending in that principal head, receives auś for jas and śas.
-- reading: 7.1.21 | eightLong | Kāśikā takes ā formation as prior and treats auś as an exception to numeral luk but not internal compound luk | Original numeral, current last member after 7.2.84, principal role and live suP | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.21.htm
theorem eightLong : RuleExact "7.1.21" (run (.both .pl) eight) eightSpec := by
  refine ⟨?_,⟨⟨⟨"aṣṭā".data,.numeral "aṣṭan".data .principal,.masculine⟩,
    .acc,.pl,.replace "auś"⟩,by decide⟩,
    ⟨⟨⟨"aṣṭan".data,.numeral "aṣṭan".data .independent,.masculine⟩,
    .acc,.pl,.replace "auś"⟩,by decide⟩⟩
  intro q
  rw [at_site,eightSpec,← (numerical_iff q.host).1]
  rcases numerical_range q.host with h | h | h <;> simp [eight,h,Option.filter]
  all_goals intro _; exact eq_comm

-- coverage: 7.1.22 | satLuk | Luk removes the two direct plural endings after principal ṣaṭ, excluding the ā branch of aṣṭan.
-- reading: 7.1.22 | satLuk | Kāśikā and Nyāsa exclude subordinate numerals and give priority to 7.1.21, with ḍati understood as taddhita | Live suP, saṃkhyā status, original and present final member and compound role | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.22.htm
theorem satLuk : RuleExact "7.1.22" (run (.both .pl) drop) dropSpec := by
  refine ⟨?_,⟨⟨⟨"pañcan".data,.numeral "pañcan".data .principal,.masculine⟩,
    .nom,.pl,.luk⟩,by decide⟩,
    ⟨⟨⟨"pañcan".data,.numeral "pañcan".data .subordinate,.masculine⟩,
    .nom,.pl,.luk⟩,by decide⟩⟩
  intro q
  rw [at_site,dropSpec,← (numerical_iff q.host).2.1]
  rcases numerical_range q.host with h | h | h <;> simp [drop,h,Option.filter]
  all_goals intro _; exact eq_comm

/-! ### Neuter singular

The five entries are the two suffix classes ḍatara and ḍatama and
the three lexical items itara, anyatara and anya. For example katara
and katama illustrate classes. Their spelling alone cannot enumerate
the domain. See the explanation at
https://brijs.github.io/ashtadhyayi-explorer/sutra/7.1.25/
We follow the Kāśikā's division of 7.1.26. It bars adḍ after ekatara
in either register and after itara in Vedic only. In both instances
the general am of 7.1.24 is available again. The output is the technical
substitute, retaining the ḍ marker of adḍ. The subsequent stem adjustment
and final-stop treatment are not applied here.
-/
inductive Head where
  | lexical (name : String)
  | datara (base : String)
  | datama (base : String)
  deriving DecidableEq

structure Singular where
  stem : List Char
  head : Head
  gender : Gender
  mode : B161.Register

inductive Route where
  | ordinary | excluded | special
  deriving DecidableEq

def route (r : B161.Register) : Head → Route
  | .datara x => if x = "eka" then .excluded else .special
  | .datama _ => .special
  | .lexical x =>
    if x = "itara" ∧ r = .vedic then .excluded
    else if x ∈ ["itara","anyatara","anya"] then .special
    else .ordinary

def five (h : Head) : Prop :=
  (∃ x, h = .datara x) ∨ (∃ x, h = .datama x) ∨
  h = .lexical "itara" ∨ h = .lexical "anyatara" ∨ h = .lexical "anya"

def forbidden (r : B161.Register) (h : Head) : Prop :=
  h = .datara "eka" ∨ (r = .vedic ∧ h = .lexical "itara")

theorem route_table (r : B161.Register) (h : Head) :
    (route r h = .excluded ↔ forbidden r h) ∧
    (route r h = .special ↔ five h ∧ ¬ forbidden r h) := by
  cases h with
  | datara x => by_cases he : x = "eka" <;> simp [route, five, forbidden, he]
  | datama x => simp [route, five, forbidden]
  | lexical x =>
    by_cases hi : x = "itara"
    · subst x; cases r <;> simp [route,five,forbidden]
    · cases r <;> by_cases hx : x = "anyatara" <;> by_cases hy : x = "anya" <;>
        simp [route, five, forbidden, hi,hx,hy]

inductive Question where
  | elision | am | add | ban

/-- Resolve the frame once. Asking for the prohibition isolates the
instances where am wins specifically through blocking adḍ. -/
def directSg (b : Singular) (ask : Question) : Option B160.Ending := do
  guard (b.gender = .neuter)
  let deflt := B160.directEnding ⟨b.stem,.common,true⟩ .nom .sg
  match deflt with
  | .luk => match ask with
    | .elision => return .luk
    | _ => none
  | .replace "am" =>
    match ask,route b.mode b.head with
    | .add,.special => return .replace "adḍ"
    | .am,.excluded | .am,.ordinary | .ban,.excluded => return deflt
    | _,_ => none
  | _ => none

def singularRun (k : Question) := run (.both .sg) (directSg · k)

def shortA (b : Singular) := ∃ p, b.stem = p ++ ['a']

def condition (k : Question) (b : Singular) (after : B160.Ending) : Prop :=
  match k with
  | .elision => ¬shortA b ∧ after = .luk
  | .am => shortA b ∧ (¬five b.head ∨ forbidden b.mode b.head) ∧ after = .replace "am"
  | .add => shortA b ∧ (five b.head ∧ ¬ forbidden b.mode b.head) ∧ after = .replace "adḍ"
  | .ban => shortA b ∧ forbidden b.mode b.head ∧ after = .replace "am"

def singularSpec (k : Question) (q : Request Singular) :=
  Slot (.both .sg) q.c q.n ∧
    (q.host.gender = .neuter ∧ condition k q.host q.proposed)

private theorem sg_step (b : Singular) (a : B160.Ending) (k : Question) :
    directSg b k = some a ↔ b.gender = .neuter ∧ condition k b a := by
  have short : shortA b ↔ b.stem.getLast? = some 'a' := List.getLast?_eq_some_iff.symm
  have he := (route_table b.mode b.head).1
  have hs := (route_table b.mode b.head).2
  have other : (¬five b.head ∨ forbidden b.mode b.head) ↔ route b.mode b.head ≠ .special := by
    rw [Ne,hs]
    by_cases hf : five b.head <;> simp [hf]
  by_cases hn : b.gender = .neuter
  · cases k <;> simp only [condition,other,short,← hs] <;>
      (try simp only [← he]) <;>
      by_cases ha : b.stem.getLast? = some 'a' <;>
      cases hr : route b.mode b.head <;>
      simp [directSg,guard,hn,B160.directEnding,ha,hr]
    all_goals exact eq_comm
  · simp [directSg,guard,hn]; exact nofun

theorem sg_iff (k : Question) (q : Request Singular) :
    singularRun k q = true ↔ singularSpec k q := by
  rw [singularRun,at_site,singularSpec,sg_step]

def neut (s : String) (h : Head) (r := B161.Register.ordinary) : Singular :=
  ⟨s.data,h,.neuter,r⟩

-- coverage: 7.1.23 | neuterLuk | Both singular direct endings disappear by luk after a neuter outside the short-a exception.
-- reading: 7.1.23 | neuterLuk | Kāśikā gives luk priority over a later tyadādi change, using the aṅga before that change | Gender, current stem and live su or am among all slots | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem neuterLuk : RuleExact "7.1.23" (singularRun .elision) (singularSpec .elision) := by
  exact ⟨sg_iff _,⟨⟨neut "madhu" (.lexical "madhu"),.acc,.sg,.luk⟩,by decide⟩,
    ⟨⟨neut "vana" (.lexical "vana"),.nom,.sg,.luk⟩,by decide⟩⟩

-- coverage: 7.1.24 | neuterAm | Short-a neuters receive am for both su and am except where adḍ prevails.
-- reading: 7.1.24 | neuterAm | Kāśikā prescribes the whole am including its vowel and restores that outcome under 7.1.26 | Present stem, gender, lexical and derivational head, register and suP slot | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem neuterAm : RuleExact "7.1.24" (singularRun .am) (singularSpec .am) := by
  exact ⟨sg_iff _,⟨⟨neut "nema" (.lexical "nema"),.nom,.sg,.replace "am"⟩,by decide⟩,
    ⟨⟨neut "katara" (.datara "kim"),.acc,.sg,.replace "am"⟩,by decide⟩⟩

-- coverage: 7.1.25 | fiveNeuters | The two suffix classes and itara, anyatara, anya substitute adḍ in the two direct singulars outside the prohibitions.
-- reading: 7.1.25 | fiveNeuters | Kāśikā five-head reading with ḍatara and ḍatama taken as suffixes, accounting for 7.1.26 | Derivational suffix with underlying base or lexical head, gender, stem, register and live suP | https://brijs.github.io/ashtadhyayi-explorer/sutra/7.1.25/
theorem fiveNeuters : RuleExact "7.1.25" (singularRun .add) (singularSpec .add) := by
  exact ⟨sg_iff _,⟨⟨neut "katama" (.datama "kim"),.acc,.sg,.replace "adḍ"⟩,by decide⟩,
    ⟨⟨neut "nema" (.lexical "nema"),.nom,.sg,.replace "adḍ"⟩,by decide⟩⟩

-- coverage: 7.1.26 | prohibitions | The two direct singulars of neuter Vedic itara and of ekatara in either register retain the general am in place of adḍ.
-- reading: 7.1.26 | prohibitions | Kāśikā and Nyāsa divide the prohibition, applying the separate negative to ekatara in both registers | Derivational head, short-a test on present stem, grammatical gender, register and suP slot | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.26.htm
theorem prohibitions : RuleExact "7.1.26" (singularRun .ban) (singularSpec .ban) := by
  exact ⟨sg_iff _,⟨⟨neut "itara" (.lexical "itara") .vedic,.acc,.sg,.replace "am"⟩,by decide⟩,
    ⟨⟨neut "itara" (.lexical "itara"),.acc,.sg,.replace "am"⟩,by decide⟩⟩

theorem separateBan (r : B161.Register) :
    directSg (neut "ekatara" (.datara "eka") r) .ban = some (.replace "am") ∧
    directSg (neut "ekatama" (.datama "eka") r) .ban = none := by
  cases r <;> decide

end Direct

/-! ## Three verbal substitutions

Affix names below are grammatical identities in canonical IAST, retaining
markers. Plain text homophones are not affix names. Test the perfect
before subsequent contraction and reduplication. The optional rules
license a retained affix as one path only within their own domain.
No event is recorded for mere inapplicability.
-/

structure Perfect where
  stem : List Char
  affix : String
  outcome : List Char

def perfect (q : Perfect) : Bool :=
  let produced := (B161.perfectEdit q.stem q.affix).map fun e =>
    q.stem ++ (e.applyTo q.affix).data
  decide (produced = some q.outcome)

def perfectSpec (q : Perfect) : Prop :=
  ∃ first, q.stem = first ++ ['ā'] ∧ q.affix = "ṇal" ∧
    q.outcome = first ++ ['ā','a','u']

-- coverage: 7.1.34 | perfectAu | Ṇal alone becomes au following a long-ā aṅga, preserving the entire stem at this step.
-- reading: 7.1.34 | perfectAu | Kāśikā orders the au substitution before coalescence and reduplication, with au written as the IAST digraph | Current segmented aṅga and technical suffix identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem perfectAu : RuleExact "7.1.34" perfect perfectSpec := by
  refine ⟨?_,⟨⟨"pā".data,"ṇal","pāau".data⟩,by decide⟩,
    ⟨⟨"pa".data,"ṇal","paau".data⟩,by decide⟩⟩
  intro q
  simp only [perfect,decide_eq_true_eq,B161.perfectEdit,Bool.and_eq_true,beq_iff_eq]
  split
  · rename_i h
    obtain ⟨xs,hx⟩ := List.getLast?_eq_some_iff.mp h.1
    change some (q.stem ++ ['a','u']) = some q.outcome ↔ _
    rw [Option.some.injEq]
    constructor
    · intro he; exact ⟨xs,hx,h.2,by rw [← he,hx,List.append_assoc]; rfl⟩
    · rintro ⟨p,hp,_,he⟩; rw [he,hp,List.append_assoc]; rfl
  · rename_i h
    apply iff_of_false (by simp)
    rintro ⟨xs,hx,ha,_⟩
    exact h ⟨List.getLast?_eq_some_iff.mpr ⟨_,hx⟩,ha⟩

inductive Intent where
  | benediction | command | request | other
  deriving DecidableEq

structure Directive where
  use : Intent
  suffix : String
  outcome : String

def blessing (q : Directive) : Bool :=
  let e := match q.suffix with
    | "tu" => some B161.Ending.tu
    | "hi" => some .hi
    | _ => none
  let xs := e.toList.flatMap (B161.blessingChoices (q.use == .benediction))
  xs.length == 2 && xs.contains q.outcome

def blessingSpec (q : Directive) : Prop :=
  q.use = .benediction ∧ (q.suffix = "tu" ∨ q.suffix = "hi") ∧
    (q.outcome = q.suffix ∨ q.outcome = "tātaṅ")

-- coverage: 7.1.35 | optionalTat | In blessing use, tu and hi each alternate with whole tātaṅ before any loss of hi.
-- reading: 7.1.35 | optionalTat | Kāśikā takes the ṅ marker to block strengthening and replaces the whole suffix optionally | Speech act and live affix identity, before separate hi deletion | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem optionalTat : RuleExact "7.1.35" blessing blessingSpec := by
  refine ⟨?_,⟨⟨.benediction,"hi","tātaṅ"⟩,by decide⟩,
    ⟨⟨.command,"hi","tātaṅ"⟩,by decide⟩⟩
  rintro ⟨u,e,w⟩
  by_cases ht : e = "tu"
  · subst e; cases u <;> simp [blessing,blessingSpec,B161.blessingChoices,B161.Ending.text]
  by_cases hh : e = "hi"
  · subst e; cases u <;> simp [blessing,blessingSpec,B161.blessingChoices,B161.Ending.text]
  · simp [blessing,blessingSpec,ht,hh]

/-- The names distinguish the lexical root of knowing from every
homonym, with arbitrary other roots represented by other. -/
inductive Root where
  | vidKnow | vidOther | other

structure Participle where
  root : Root
  affix : String
  outcome : String

def participle (q : Participle) : Bool :=
  match q.root with
  | .other => false
  | r =>
    let lemma := match r with
      | .vidKnow => B161.Root.vidKnow
      | _ => B161.Root.vidObtain
    let paths := B161.participleChoices lemma q.affix
    paths != [q.affix] && paths.contains q.outcome

def participleSpec (q : Participle) : Prop :=
  q.root = .vidKnow ∧ q.affix = "śatṛ" ∧ (q.outcome = "śatṛ" ∨ q.outcome = "vasu")

-- coverage: 7.1.36 | optionalVasu | Vid in the knowledge sense licenses both vasu and retained śatṛ for the participial suffix.
-- reading: 7.1.36 | optionalVasu | The alternative reading reported by Kāśikā carries anyatarasyām forward from 7.1.35 | Disambiguated root immediately before the kṛt affix and technical suffix identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem optionalVasu : RuleExact "7.1.36" participle participleSpec := by
  refine ⟨?_,⟨⟨.vidKnow,"śatṛ","vasu"⟩,by decide⟩,
    ⟨⟨.vidOther,"śatṛ","vasu"⟩,by decide⟩⟩
  rintro ⟨r,a,w⟩
  cases r <;> by_cases ha : a = "śatṛ" <;>
    simp [participle,participleSpec,B161.participleChoices,ha]

end Panini.Certified.Declension
