import Panini.Derivation.Habitual
import Panini.Certified.VerbalAttestations
import Panini.Certified.ClusterChanges
import Panini.Whole.StriyaResolved
import Panini.Whole.EkaCopy

/-!
# Why māṣavāpinī still has a retroflex alternative

Ordinary agent, a nominal object denoting a kind, and feminine nominative
singular at pause. The earlier Habitual.practice calculation stops with
masculine words. We return to its marked suffix and graded verb, before
masculine singular loss of n. We require independent usage evidence for
the base with the semantics of 3.2.81. The evidence is lemmatized as in
VerbalAttestations, with inflection and retroflexion undone. A missing
or ambiguous record precludes this inference only. We inherit ordinary
upapada compounding and inner suP loss. No competing kṛts or accents.
HabitKrt concerns different intransitive roots and 3.2.136/141.

* Kāśikā 3.2.81, examples from kaṣāyapāyiṇo gandhārāḥ through
  sauvīrapāyiṇo bāhlīkāḥ, and the kulmāṣakhāda exclusion. Nyāsa on
  kṣīrapāyiṇaḥ distinguishes recurrence from disposition and cites yuk.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.81.htm
* Kāśikā 8.4.11, first stem examples māṣavāpiṇau and māṣavāpinau,
  then the passage after gargabhaginī giving māṣavāpiṇī and māṣavāpinī.
  The kṛdanta vāpin is already the second member before feminine ī.
  Nyāsa on the dual explicitly selects 3.2.81 over 3.2.78.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.11.htm
* Kāśikā 4.1.5, the n-final grant. Kāśikā 6.1.68, su after long ṅī.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.5.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm
* Kāśikā 8.4.12–13, obligatory ṇ for monosyllabic or velar-containing
  second members. Neither condition holds of vāpin or pāyin.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.12.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.13.htm
-/

namespace Panini.Whole.HabitWitness

open Batch Certified Derivation.Habitual
open VerbalAttestations (Corpus Use Evidence)

abbrev Sources := Corpus (Use × VerbalAttestations.Predication)

structure Input where
  item : Item
  habitual : Bool
  sources : Sources

def first (i : Item) := iast i.word
def gloss (i : Item) : String :=
  match i.verb with
  | .sow => "sow"
  | .chew => "eat"
  | _ => "drink"

def frame (i : Item) : RecurringActs.Frame :=
  {root := iast i.verb.code, last := (iast i.verb.code).takeRight 1,
   u := (Scene.practice i false).parse.companion}

def context (i : Item) : Use × VerbalAttestations.Predication :=
  (⟨frame i,gloss i⟩,.recurrence)

/-- The evidence checker takes the vowel grade *before* yuk. Habitual.before
has already inserted y in the completed pre-suffix segment. -/
def trial (x : Input) : VerbalAttestations.Repeated :=
  {q := RecurringActs.attach (frame x.item) "ṇini",
   focus := if x.habitual then .habit else .recurrence,
   gloss := gloss x.item, sources := x.sources,
   host := if x.item.verb = .drink then iast x.item.verb.code
           else iast (before x.item.verb)}

def eligible (x : Input) :=
  (menu (.practice x.item x.habitual)).contains .nini &&
    VerbalAttestations.frequent (trial x)

def preN (i : Item) := if i = .beans then "vāpi" else "pāyi"

def Domain (x : Input) :=
  (x.habitual = false ∧ x.item ≠ .gruel) ∧
  Evidence x.sources (context x.item) [first x.item,preN x.item ++ "n"]

-- connects: Panini.Derivation.Habitual | Panini.Certified.VerbalAttestations | eligible_iff | The earlier closed menu and a witness without a homophonous rival agree on the same marked formation.
theorem eligible_iff (x : Input) : eligible x = true ↔ Domain x := by
  have m : admits (.practice x.item x.habitual) = true ↔
      x.habitual = false ∧ x.item ≠ .gruel := by
    simp [admits]
  rw [eligible,Bool.and_eq_true,List.contains_iff_mem,(choices _).1,m,
    VerbalAttestations.exactFrequent.iff_spec,Domain]
  apply and_congr_right
  rintro ⟨h,g⟩
  have ag : RecurringActs.Agent (frame x.item) := rfl
  have no : RecurringActs.Nominal (frame x.item) :=
    ⟨first x.item,.object,.kind,rfl⟩
  have take : RecurringActs.Takes (RecurringActs.attach (frame x.item) "ṇini") "ṇini" :=
    ⟨_,rfl,(RecurringActs.formation_iff ..).mpr rfl⟩
  have exc : ¬ VerbalAttestations.Meal (frame x.item) := by
    intro e
    have k := e.1
    cases t : x.item <;> rw [t] at k <;> first | contradiction | exact g t
  have recFrame : (RecurringActs.attach (frame x.item) "ṇini").f = frame x.item := rfl
  simp only [VerbalAttestations.Frequent,trial,h,Bool.false_eq_true,if_false,recFrame,
    ag,no,exc,not_false_eq_true,take,true_and]
  cases t : x.item with
  | gruel => exact (g t).elim
  | beans =>
    have y : ("vāp".toList.getLast? == some 'ā') = false := rfl
    simp only [Item.verb,reduceCtorEq,if_false,show iast (before .sow) = "vāp" by rfl,y,
      Bool.false_eq_true,false_and,not_false_eq_true,true_and,false_or,exists_eq_left]
    rfl
  | milk | sour | decoction =>
    have y : ("pā".toList.getLast? == some 'ā') = true := rfl
    simp only [Item.verb,if_true,Verb.code,show iast "pA" = "pā" by rfl,y,
      true_and,not_true_eq_false,false_and,or_false,exists_eq_left]
    rfl

/-- A second member still ending at the n of the kṛt derivative.
The left and right spellings keep the compound boundary available. -/
structure Seam where
  left : String
  right : String
  deriving DecidableEq

def join (i : Item) : Seam :=
  let suffix := String.join ((overt .nini).map fun
    | .v .i .. => "i"
    | .c (.stop .dental .nasal) => "n"
    | _ => "")
  ⟨first i,iast (before i.verb) ++ suffix⟩

def expected (i : Item) : Seam := ⟨first i,preN i ++ "n"⟩

theorem transferred (i : Item) (h : i ≠ .gruel) : join i = expected i := by
  rw [join,(marker_effects .nini).1,vowel_grades]
  cases i <;> first | rfl | contradiction

def start : Pass Input Suffix Seam where
  accepts := Domain
  allows x a s := Domain x ∧ a = .nini ∧ s = expected x.item
  run x := if eligible x then [(.nini,join x.item)] else []
  checked := by
    intro x a s
    rw [List.mem_ite_nil_right,eligible_iff]
    apply and_congr_right
    intro d
    simp [transferred x.item d.1.2,eq_comm]
  progress := by
    intro x
    exact ⟨fun h => ⟨_,_,h,rfl,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

def stem (s : Seam) : Feminines.Stem :=
  {word := s.left ++ s.right, citation := s.right, kind := .other, suffixName := "ṇini"}

def suSite : LexicalChanges.LossSite :=
  ⟨[.p .n],.ii,.ngi,.su,false,.p .s,[],[.p .n,.ii]⟩

def ready (s : Seam) :=
  (Striya.casesOf (stem s) .nom .sg).contains (VanStem.original (stem s) .ngip,"su") &&
    AgeStem.audible .ngip == [B008.oral .ii] &&
    EkaCopy.residue .nominative == [.c .s] && LexicalChanges.loss68 suSite

def Feminine (s : Seam) :=
  VanStem.Reading (stem s) (VanStem.original (stem s) .ngip) ∧
    LexicalChanges.EndingLoss suSite

-- connects: Panini.Whole.StriyaResolved | Panini.Certified.LexicalChanges | ready_iff | Check the surviving n-final proposal with su, then delete its one surviving consonant after the long feminine vowel.
theorem ready_iff (s : Seam) : ready s = true ↔ Feminine s := by
  have a : (AgeStem.audible .ngip == [B008.oral .ii]) = true := rfl
  have b : (EkaCopy.residue .nominative == [.c .s]) = true := rfl
  have c : B063.sup .nom .sg = "su" := rfl
  simp only [ready,Bool.and_eq_true,List.contains_iff,Striya.resolved,c,a,b,
    and_true,LexicalChanges.exactEnding.iff_spec,Feminine]

open ClusterChanges (Letter lit)

/-- IAST on the four accepted bases only. An unrecognized intervener
cannot pass the certified transparency test. -/
def letter : Char → Letter
  | 'a' => lit .a | 'ā' => .plain .aa | 'i' => lit .i | 'ī' => .plain .ii
  | 'r' => lit .r | 'ṣ' => lit .«ṣ» | 'm' => lit .m | 'y' => lit .y
  | 'k' => lit .k | 'n' => lit .n | 'v' => lit .v | 'p' => lit .p
  | 's' => lit .s | _ => .other

def readLetters : List Char → List Letter
  | [] => []
  | 'a' :: 'u' :: cs => lit .au :: readLetters cs
  | c :: cs => letter c :: readLetters cs

/-- Find the last trigger in the first member. The gap includes the
whole second member up to the historical nasal, excluding outer ī.
The diagnostic control changes the position label alone. -/
def contact (s : Seam) (retro : Bool) : ClusterChanges.Compound :=
  let l := readLetters s.left.toList
  let r := readLetters s.right.toList
  let tail := l.reverse.takeWhile (fun c => !ClusterChanges.cause c)
  let source := (l.reverse.drop tail.length).headD .other
  {w := ClusterChanges.propose source (tail.reverse ++ r.dropLast)
      (if retro then .«ṇ» else .n),
   target := if r.getLast? == some (lit .n) then .stemEnd else .second,
   first := s.left, firstForm := l, second := s.right, secondForm := r}

def passN (s : Seam) (b : Bool) :=
  ClusterChanges.stemOption (contact s b) &&
    (b || !(ClusterChanges.mono (contact s true) || ClusterChanges.velar (contact s true)))

def License (s : Seam) (b : Bool) :=
  ClusterChanges.StemSpec (contact s b) ∧
   (b = true ∨ ¬ (ClusterChanges.MonoSpec (contact s true) ∨
     ClusterChanges.VelarSpec (contact s true)))

theorem license_iff (s : Seam) (b : Bool) : passN s b = true ↔ License s b := by
  simp only [passN,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,ClusterChanges.exactStem.iff_spec,ClusterChanges.exactMono.iff_spec,
    ClusterChanges.exactVelar.iff_spec,License]

def nasal (b : Bool) := if b then "ṇ" else "n"

def spell (s : Seam) (b : Bool) :=
  s.left ++ s.right.dropRight 1 ++ nasal b ++ String.join ((AgeStem.audible .ngip).map AgeStem.spell)

def finish : Pass Seam Bool String where
  accepts s := Feminine s ∧ ∃ b, License s b
  allows s b w := Feminine s ∧ License s b ∧ w = spell s b
  run s := if ready s then
    ([false,true].filter (passN s)).map fun b => (b,spell s b) else []
  checked := by
    intro s b w
    have p : b ∈ [false,true] := by cases b <;> decide
    simp only [List.mem_ite_nil_right,ready_iff,List.mem_map,List.mem_filter,
      Prod.mk.injEq,license_iff]
    constructor
    · rintro ⟨f,_,⟨_,l⟩,rfl,rfl⟩
      exact ⟨f,l,rfl⟩
    · rintro ⟨f,l,rfl⟩
      exact ⟨f,b,⟨p,l⟩,rfl,rfl⟩
  progress := by
    intro _
    exact ⟨fun ⟨f,b,l⟩ => ⟨b,_,f,l,rfl⟩,fun ⟨b,_,f,l,_⟩ => ⟨f,b,l⟩⟩

theorem variants (i : Item) (h : i ≠ .gruel) (b : Bool) :
    Feminine (expected i) ∧ License (expected i) b := by
  rw [← ready_iff,← license_iff]
  cases i <;> cases b <;> first | contradiction | decide +kernel

theorem feeds : start.Feeds finish := by
  rintro x _ _ ⟨d,_,rfl⟩
  have t := variants x.item d.1.2 false
  exact ⟨t.1,false,t.2⟩

def grammar := start.chain finish feeds
def base (i : Item) (b : Bool) := first i ++ preN i ++ nasal b

theorem spelling (i : Item) (b : Bool) : spell (expected i) b = base i b ++ "ī" := by
  cases i <;> rfl

theorem path_iff (x : Input) (a : Suffix) (s : Seam) (b : Bool) (w : String) :
    ((a,s,b),w) ∈ grammar.run x ↔
      Domain x ∧ a = .nini ∧ s = expected x.item ∧ w = base x.item b ++ "ī" := by
  rw [grammar.checked]
  constructor
  · rintro ⟨⟨d,rfl,rfl⟩,_,_,rfl⟩
    exact ⟨d,rfl,rfl,spelling _ _⟩
  · rintro ⟨d,rfl,rfl,rfl⟩
    have v := variants x.item d.1.2 b
    exact ⟨⟨d,rfl,rfl⟩,v.1,v.2,(spelling _ _).symm⟩

-- connects: Panini.Derivation.Habitual | Panini.Whole.StriyaResolved | sound_complete | The graded ṇini agent, with n still present, licenses a feminine nominative that exposes the historical second-member nasal.
-- connects: Panini.Certified.VerbalAttestations | Panini.Certified.ClusterChanges | sound_complete | Both n and ṇ survive exactly for the supported recurrence inputs in this sample.
theorem sound_complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Domain x ∧ ∃ b, w = base x.item b ++ "ī" := by
  rw [grammar.realizes]
  constructor
  · rintro ⟨⟨a,s,b⟩,p⟩
    obtain ⟨d,_,_,e⟩ := (path_iff ..).mp ((grammar.checked ..).mpr p)
    exact ⟨d,b,e⟩
  · rintro ⟨d,b,e⟩
    exact ⟨(.nini,expected x.item,b),(grammar.checked ..).mp
      ((path_iff ..).mpr ⟨d,rfl,rfl,e⟩)⟩

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

theorem continues {x : Input} {a : Suffix} {s : Seam} (h : (a,s) ∈ start.run x) :
    ∃ b w, ((a,s,b),w) ∈ grammar.run x := start.continues finish feeds h

/-- A finite corpus scan, one stem and at most two phonological paths.
All scans use structural list operations. No search fuel is supplied. -/
theorem bounded (x : Input) : (grammar.outputs x).length ≤ 2 := by
  rw [grammar,Pass.outputs_chain]
  change ((if eligible x then [(.nini,join x.item)] else []).map
    (Prod.snd : Suffix × Seam → Seam) |>.flatMap finish.outputs).length ≤ 2
  split
  · simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    unfold Pass.outputs finish
    simp only [List.length_map]
    split
    · rw [List.length_map]
      exact List.length_filter_le _ _
    · decide
  · decide

private theorem cancel (s t u : String) : s ++ u = t ++ u ↔ s = t := by
  constructor
  · intro h
    have p : s.toList ++ u.toList = t.toList ++ u.toList := congrArg String.toList h
    exact congrArg String.mk ((List.append_left_inj _).mp p)
  · rintro rfl
    rfl

/-- The new feminine singular and the earlier masculine dual preserve
exactly the same nasal alternatives. This is a correspondence of
outputs after factoring out two different endings, not a derivation
of one inflected word from the other. -/
-- connects: Panini.Derivation.Habitual | Panini.Certified.ClusterChanges | dual_iff | Compare the surviving nasal of each earlier dual with the new feminine under independent evidence for the base.
theorem dual_iff (x : Input) (u : String) :
    u ++ "ī" ∈ grammar.outputs x ↔ Domain x ∧
      u ++ "au" ∈ words (.practice x.item x.habitual) .du := by
  rw [sound_complete]
  apply and_congr_right
  intro d
  have e : words (.practice x.item x.habitual) .du =
      [base x.item false ++ "au",base x.item true ++ "au"] := by
    rw [d.1.1]
    have g := d.1.2
    cases t : x.item <;> first | rfl | exact (g t).elim
  simp only [e,cancel,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨b,h⟩
    cases b
    · exact .inl h
    · exact .inr h
  · rintro (h|h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩

/-- Stem-normalized records. For gruel the attested head has aṇ. -/
def citations : Sources :=
  {citations := [
     ⟨context .beans,["māṣa","vāpin"]⟩,
     ⟨context .milk,["kṣīra","pāyin"]⟩,
     ⟨context .decoction,["kaṣāya","pāyin"]⟩,
     ⟨context .sour,["sauvīra","pāyin"]⟩,
     ⟨context .gruel,["kulmāṣa","khāda"]⟩]}

def sample (i : Item) : Input := ⟨i,false,citations⟩

/-- The attested pair in each gender agrees up to order. -/
theorem attested :
    words (.practice .beans false) .du = ["māṣavāpinau","māṣavāpiṇau"] ∧
    grammar.outputs (sample .beans) = ["māṣavāpinī","māṣavāpiṇī"] := by
  exact ⟨repeated_actions.2.2.2.1,by decide +kernel⟩

/-- Predicted feminine forms. 3.2.81 itself illustrates masculine
plurals of the three drinking terms. -/
theorem predictions :
    grammar.outputs (sample .milk) = ["kṣīrapāyinī","kṣīrapāyiṇī"] ∧
    grammar.outputs (sample .decoction) = ["kaṣāyapāyinī","kaṣāyapāyiṇī"] ∧
    grammar.outputs (sample .sour) = ["sauvīrapāyinī","sauvīrapāyiṇī"] := by
  decide +kernel

/-- Change the predication only, add a competing homophone, try the
explicit exception, or demote n to an internal sound of the second
member. Masculine singular loss of n does not carry over either. -/
theorem controls :
    grammar.outputs {sample .beans with habitual := true} = [] ∧
    grammar.outputs ⟨.beans,false,{citations with
      rivals := [⟨context .beans,["māṣa","vāpin"]⟩]}⟩ = [] ∧
    grammar.outputs (sample .gruel) = [] ∧
    ClusterChanges.stemOption {contact (expected .beans) true with target := .second} = false ∧
    words (.practice .beans false) .sg = ["māṣavāpī"] ∧
    "māṣavāpī" ∉ grammar.outputs (sample .beans) := by
  decide +kernel

end Panini.Whole.HabitWitness
