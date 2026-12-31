import Panini.Whole.Pass
import Panini.Derivation.Markers
import Panini.Certified.Tense
import Panini.Certified.Habitual
import Panini.Certified.Absolutives
import Panini.Certified.PastStems
import Panini.Certified.Retention
import Panini.Certified.PronounChanges
import Panini.Certified.AccentBases

/-!
# Two independent present kṛt histories behind -amāna

Unprefixed ordinary bhvādi pūṅ, yaj and vah. The effective root before
the audible theme is lexical data here (in particular pav, with the
grade and glide already accounted for). The input offers possible
interpretations of the same event. `plain` admits an unqualified agent
reading. The list records candidate special readings of this action.
Both can be under consideration. This is ambiguity across readings,
without claiming free variation on a single interpretation.

These are direct 3.2.128 and 129, with neither a laṭ substitute nor any
pada test. Unlike SatChoice, PartNasal and LastTone, this considers no
śatṛ, śānac, feminine formation or indh. The common ś marker feeds śap.
At the resulting junction, muk preempts iy even though the overt affix
behaves as ṅit. The two surviving n-it and c-it histories give different
accent proposals on one spelling. Output is an uninflected IAST stem
and its independent peak, before other accent rules or dependent svarita.
No object-as-agent transfer, Vedic exceptions, competing kṛt families,
lexicalized senses or later inflection.

Kāśikā and Nyāsa on direct suffixes, pavamāna, yajamāna and vahamāna
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.128.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.129.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.113.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.68.htm
Kāśikā on the loss of the immediate short-a condition for iy
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.4.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.81.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.82.htm
The two affix accents in the Kāśikā's numbering
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.163.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.197.htm
-/

namespace Panini.Whole.LivingKrt
open Batch Certified Derivation
open B008 (Phone oral)
open B132 (Pattern)

inductive Root where
  | pung | yaj | vah
  deriving DecidableEq

def Root.key : Root → String
  | .pung => "pūṅ" | .yaj => "yaj" | .vah => "vah"

def Root.body : Root → String
  | .pung => "pav" | .yaj => "yaj" | .vah => "vah"

inductive Affix where
  | shanan | canash
  deriving DecidableEq

structure Input where
  root : Root
  time : Tense.Calendar
  agent : Bool := true
  plain : Bool := true
  readings : List Habitual.Reading := []

def Special (i : Input) :=
  .disposition ∈ i.readings ∨ .lifeStage ∈ i.readings ∨ .ability ∈ i.readings

def Simple (i : Input) :=
  i.plain = true ∧ (i.root = .pung ∨ i.root = .yaj)

def License (i : Input) (a : Affix) :=
  Tense.Present i.time ∧ i.agent = true ∧
  match a with
  | .shanan => Simple i
  | .canash => Special i

def Domain (i : Input) :=
  Tense.Present i.time ∧ i.agent = true ∧ (Simple i ∨ Special i)

def Affix.label : Affix → String
  | .shanan => "śānan" | .canash => "cānaś"

def query (i : Input) (a : Affix) : Habitual.Query :=
  {stem := .root i.root.key, present := Tense.going i.time,
   role := if i.agent then .agent else .object, readings := i.readings,
   result := .give [.base (.root i.root.key),.krt a.label]}

def test (i : Input) : Affix → Bool
  | .shanan => i.plain && Habitual.purifying (query i .shanan)
  | .canash => Habitual.character (query i .canash)

-- connects: Panini.Certified.Tense | Panini.Certified.Habitual | test_iff | Every supplied span must contain the reference time before either independent agent prescription can contribute.
theorem test_iff (i : Input) (a : Affix) : test i a = true ↔ License i a := by
  have keys : (i.root.key = "pūṅ" ∨ i.root.key = "yaj") ↔
      (i.root = .pung ∨ i.root = .yaj) := by
    cases i.root <;> decide
  cases a <;> cases h : i.agent <;>
    simp [test, Habitual.exactPurifying.iff_spec, Habitual.exactCharacter.iff_spec,
      Habitual.Purifying, Habitual.Character, Habitual.Direct, Habitual.Actor,
      ← Habitual.takes_iff, Habitual.attach, Habitual.assemble, query, Affix.label,
      Tense.going_iff, License, Simple, Special, h, keys, and_assoc, and_left_comm, and_comm]

def choices (i : Input) := [Affix.shanan,.canash].filter (test i)

theorem choices_iff (i : Input) (a : Affix) : a ∈ choices i ↔ License i a := by
  have h : a ∈ [Affix.shanan,.canash] := by cases a <;> simp
  rw [choices, List.mem_filter, and_iff_right h, test_iff]

def teaching : Affix → List Phone
  | .shanan => [.c .sh,oral .aa,.c (.stop .dental .nasal),oral .a,.c (.stop .dental .nasal)]
  | .canash => [.c (.stop .palatal .voiceless),oral .aa,.c (.stop .dental .nasal),oral .a,.c .sh]

def letter : Phone → Char
  | .v .aa .. => 'ā'
  | .v .a .. => 'a'
  | .c (.stop .dental .nasal) => 'n'
  | .c (.stop .palatal .voiceless) => 'c'
  | .c .sh => 'ś'
  | _ => '?'

def log (a : Affix) := Markers.parse (.affix false false) (teaching a)
def audible (a : Affix) := (Markers.audible (log a)).map letter
def tags (a : Affix) := (Markers.deleted (log a)).map letter

theorem parsing (a : Affix) :
    Markers.source (log a) = teaching a ∧ audible a = ['ā','n','a'] ∧
    tags a = (if a = .shanan then ['ś','n'] else ['c','ś']) := by
  refine ⟨(Markers.accounting _ _).1,?_⟩
  cases a <;> exact ⟨rfl,rfl⟩

def designation (a : Affix) : Absolutives.Designation :=
  {basis := .dhatoh, personal := none, markers := tags a, out := [.sarvadhatuka]}

def sarva (a : Affix) := Absolutives.assigns (designation a) .sarvadhatuka

theorem classified (a : Affix) : sarva a = true := by
  apply (Absolutives.exactSarva.iff_spec (designation a)).mpr
  refine ⟨rfl,.inr ?_,rfl⟩
  change 'ś' ∈ tags a
  rw [(parsing a).2.2]
  split <;> simp

def verbal (r : Root) (a : Affix) : PastStems.Input :=
  {root := .lex r.key, current := none, next := .other a.label, sarva := sarva a}

def base (r : Root) (a : Affix) :=
  r.body.toList ++
  if PastStems.run PastStems.sap (PastStems.trial (verbal r a) .sap) then ['a'] else []

-- connects: Panini.Certified.Absolutives | Panini.Certified.PastStems | theme | Opposite positions of the ś marker give the same short-a junction under the ordinary agent grant.
theorem theme (r : Root) (a : Affix) : base r a = r.body.toList ++ ['a'] := by
  have h := (PastStems.exactSap.iff_spec (PastStems.trial (verbal r a) .sap)).mpr
    ⟨⟨⟨classified a,rfl⟩,.inl rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [base, if_pos h]

def markerSound : Char → Sound
  | 'n' => .n | 'c' => .c | 'ś' => .«ś» | _ => .p

def classes (a : Affix) : List B063.Class := if sarva a then [.sarvadhatuka] else []

def transfer (a : Affix) : Retention.Request :=
  {left := [none], suffix := .other, front := .ordinary .a, result := .asNg,
   markers := (tags a).map markerSound, classes := classes a}

theorem effective (a : Affix) : Retention.fromClass (transfer a) = true := by
  apply (Retention.exactClass.iff_spec _).mpr
  refine ⟨?_,?_,rfl⟩
  · simp [transfer,classes,classified]
  · change ∀ mark ∈ (tags a).map markerSound, mark ≠ .p
    rw [(parsing a).2.2]
    split <;> decide

abbrev Pair := List Char × List Char

def boundary (a : Affix) (x y : Pair) : PronounChanges.Verbal :=
  {stem := x.1, root := .other, suffix := x.2, classes := classes a,
   it := if Retention.fromClass (transfer a) then [.«ṅ»] else [],
   ling := false, result := y}

def augmented (a : Affix) (x : Pair) : Pair :=
  let y := (x.1 ++ ['m'],x.2)
  if PronounChanges.muk (boundary a x y) then y else x

def iy (a : Affix) (x : Pair) :=
  PronounChanges.ngit (boundary a x (x.1,'i' :: 'y' :: x.2.drop 1))

def start (r : Root) (a : Affix) : Pair := (base r a, audible a)
def joined (r : Root) (a : Affix) := augmented a (start r a)

-- connects: Panini.Certified.PastStems | Panini.Certified.PronounChanges | junction | The actual śap vowel and residue āna license insertion at their boundary.
theorem junction (r : Root) (a : Affix) :
    joined r a = (r.body.toList ++ ['a','m'],['ā','n','a']) := by
  unfold joined start augmented
  rw [theme,(parsing a).2.1]
  dsimp only
  rw [if_pos]
  · simp
  · apply (PronounChanges.exactMuk.iff_spec _).mpr
    exact ⟨r.body.toList,rfl,rfl,by simp [boundary]⟩

-- connects: Panini.Certified.Retention | Panini.Certified.PronounChanges | preemption | The very same ṅit-like affix permits iy in the earlier window and loses that possibility after muk.
theorem preemption (r : Root) (a : Affix) :
    iy a (start r a) = true ∧ iy a (joined r a) = false := by
  constructor
  · apply (PronounChanges.exactNgit.iff_spec _).mpr
    refine ⟨?_,⟨r.body.toList,theme r a⟩,?_,['n','a'],(parsing a).2.1,?_⟩
    · simp [boundary,effective]
    · simp [boundary,classes,classified]
    · simp [boundary,start,(parsing a).2.1]
  · rw [junction,iy,← Bool.not_eq_true,PronounChanges.exactNgit.iff_spec]
    rintro ⟨_,⟨p,h⟩,_⟩
    have v := congrArg List.getLast? h
    simp [boundary] at v

def resolve (r : Root) (a : Affix) : Pair :=
  let x := joined r a
  if iy a x then (x.1,'i' :: 'y' :: x.2.drop 1) else x

theorem residue (r : Root) (a : Affix) :
    resolve r a = (r.body.toList ++ ['a','m'],['ā','n','a']) := by
  simp only [resolve,(preemption r a).2,Bool.false_eq_true,if_false]
  exact junction r a

def slp (xs : List Char) := String.mk (xs.map fun c => if c = 'ā' then 'A' else c)

def form (r : Root) (a : Affix) : AccentBases.Form :=
  let x := resolve r a
  {base := slp x.1, ending := slp x.2, markers := tags a, sarva := sarva a}

theorem count (r : Root) (a : Affix) : AccentBases.size (form r a) = 4 := by
  simp only [AccentBases.size,form,residue]
  cases r <;> rfl

def toneOK (r : Root) (a : Affix) (p : Pattern) :=
  AccentBases.nasal ⟨form r a,p⟩ || AccentBases.cit ⟨form r a,p⟩

def contour : Affix → Pattern
  | .shanan => [.udatta,.low,.low,.low]
  | .canash => [.low,.low,.low,.udatta]

-- connects: Panini.Derivation.Markers | Panini.Certified.AccentBases | tone_iff | The deleted n or c selects the peak on the four surviving vowels. The audible n alone cannot do this.
theorem tone_iff (r : Root) (a : Affix) (p : Pattern) :
    toneOK r a p = true ↔ p = contour a := by
  rw [toneOK,Bool.or_eq_true,AccentBases.exactNasals.iff_spec,AccentBases.exactCit.iff_spec]
  have el : (form r a).elided = false := rfl
  have ms : (form r a).markers = (if a = .shanan then ['ś','n'] else ['c','ś']) :=
    (parsing a).2.2
  simp only [AccentBases.Nasal,AccentBases.Cit,AccentBases.Ult,AccentBases.Initial,
    AccentBases.Peak,el,ms,count]
  cases a <;> simp [contour,B132.acute,B132.lows,List.replicate_succ]

abbrev Surface := String × Pattern

def realize (r : Root) (a : Affix) : Surface :=
  let x := resolve r a
  let vowels := (AccentBases.word (form r a)).length
  let first := B132.acute 0 (vowels - 1)
  let last := B132.acute (vowels - 1) 0
  (String.mk (x.1 ++ x.2), if toneOK r a first then first else
    if toneOK r a last then last else [])

theorem realized (r : Root) (a : Affix) :
    realize r a = (r.body ++ "amāna",contour a) := by
  simp only [realize,residue,AccentBases.size_iff,count,tone_iff]
  cases r <;> cases a <;> decide

def derive (i : Input) := (choices i).map fun a => (a,realize i.root a)

def Reading (i : Input) (a : Affix) (w : Surface) :=
  License i a ∧ w = (i.root.body ++ "amāna",contour a)

-- connects: Panini.Certified.Habitual | Panini.Certified.AccentBases | derive_iff | The two direct agent readings survive precisely with their own independent pitch on the augmented stem.
theorem derive_iff (i : Input) (a : Affix) (w : Surface) :
    (a,w) ∈ derive i ↔ Reading i a w := by
  rw [derive,List.mem_map,Reading]
  constructor
  · rintro ⟨b,h,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨(choices_iff ..).mp h,realized ..⟩
  · rintro ⟨h,rfl⟩
    exact ⟨a,(choices_iff ..).mpr h,by rw [realized]⟩

theorem progress (i : Input) : Domain i ↔ ∃ a w, Reading i a w := by
  constructor
  · rintro ⟨t,k,h|h⟩
    · exact ⟨.shanan,_,⟨t,k,h⟩,rfl⟩
    · exact ⟨.canash,_,⟨t,k,h⟩,rfl⟩
  · rintro ⟨a,_,⟨t,k,h⟩,_⟩
    refine ⟨t,k,?_⟩
    cases a
    · exact .inl h
    · exact .inr h

def grammar : Pass Input Affix Surface :=
  ⟨Domain,Reading,derive,derive_iff,progress⟩

theorem productive (i : Input) : Domain i ↔ derive i ≠ [] := grammar.productive i

/-- One finite filter and one map. Each licensed suffix gets a realization. -/
theorem bounded (i : Input) : (derive i).length ≤ 2 := by
  rw [derive,List.length_map]
  exact List.length_filter_le _ _

theorem contrast {i : Input} {a b : Affix} {u v : Surface}
    (h : (a,u) ∈ derive i) (k : (b,v) ∈ derive i) :
    u.1 = v.1 ∧ (u.2 = v.2 ↔ a = b) := by
  rw [((derive_iff ..).mp h).2,((derive_iff ..).mp k).2]
  refine ⟨rfl,?_⟩
  change contour a = contour b ↔ a = b
  cases a <;> cases b <;> decide

def rite : Input :=
  {root := .yaj,time := ⟨10,6,4,⟨9,some 1⟩,[]⟩,readings := [.ability]}

theorem worked :
    derive rite = [(.shanan, "yajamāna", [.udatta,.low,.low,.low]),
                   (.canash, "yajamāna", [.low,.low,.low,.udatta])] ∧
    derive {rite with root := .pung,readings := []} =
      [(.shanan, "pavamāna", [.udatta,.low,.low,.low])] ∧
    derive {rite with root := .vah,readings := [.lifeStage]} =
      [(.canash, "vahamāna", [.low,.low,.low,.udatta])] := by
  decide +kernel

theorem controls :
    derive {rite with agent := false} = [] ∧
    derive {rite with time := {rite.time with more := [⟨11,none⟩]}} = [] ∧
    derive {rite with root := .vah,readings := [.custom]} = [] ∧
    derive {rite with plain := false,readings := [.custom]} = [] ∧
    (.shanan,"yajamāna",contour .canash) ∉ derive rite ∧
    (.canash,"yajaiyna",contour .canash) ∉ derive rite := by
  decide +kernel

end Panini.Whole.LivingKrt
