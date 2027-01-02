import Panini.Whole.EndPerson
import Panini.Whole.RuGrammar

/-!
# From an exposed s, h or d to a spoken boundary

The prior analysis supplies a pada, the owner of its last consonant
and the segmented input before that consonant. The owner is a grammatical
identity. Here vasu is the participial suffix, sraṃs and dhvaṃs are the kvip
roots, and asti identifies the copula. The visible edge can differ from
the citation ending. The indeclinable and middle-region analyses are
independent requirements on bhuvas. See Certified.WordEndings 70–75
and the contrast of nominal and verbal environments in Batch.B189.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/

A supplied personal slot requests the parasmaipada route instead.
WeakGrade supplies its current sounds. Require actual loss of the
singleton before the stem can be read as pada-final. Keep the citation
through this loss. EndPerson studies cakās before tvam and bhavān.
Here sip may expose an original d, too. Its ru cannot be obtained by
reapplying the default to a fictitious s.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.100.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.75.htm

Use the named access and u priority of Whole.Ru for an actual ru.
Rejoin its derivation after the provenance check. Keep the ordinary
ṛc and Yajus protections of the second merger. At pause, visarga
neutralizes ru and ordinary r, while d has two audible outcomes.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.114.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/

Scope is pause, or saṃhitā with short a or a voiced nonnasal stop
of velar, dental or labial place. For connected r treatment require
short preceding a. Assume no pluta, other change to these sounds,
competing exception or further edit within the right word. Output
is unaccented IAST without a written avagraha. This does not derive
the root allomorph, register, pada status or individual word meanings.
-/

namespace Panini.Whole.BeforeContact

open Batch Certified
open B126 (Phone Form)
open WordEndings (PersonEnding)

structure Input where
  key : String
  front : Form
  before : Phone
  last : Sound
  pada : Bool := true
  vedic : Bool := false
  indeclinable : Bool := false
  midSpace : Bool := false
  ending : Option WeakGrade.Address := none
  ofRoot : Bool := false
  right : Form := []
  recital : Ru.Recital := {}

def body (i : Input) := i.front ++ [i.before]

/-! ## Which person, if any, is still visible through lopa? -/

def original (a : WeakGrade.Address) : PersonEnding :=
  match a.slot.raw.citation with
  | "tip" => .tip
  | "sip" => .sip
  | _ => .other

def history (i : Input) := i.ending.map original |>.getD .other
def current (a : WeakGrade.Address) := a.body.map EndPerson.phones

def loss (i : Input) (a : WeakGrade.Address) : LexicalChanges.LossSite :=
  ⟨body i,.p i.last,.neither,EndPerson.identity (original a),false,
    (current a).headD (.p .a),(current a).tail,body i ++ [.p i.last]⟩

def exposed (i : Input) :=
  i.pada && (match i.ending with
    | none => true
    | some a => WeakGrade.validate a a.body && LexicalChanges.loss68 (loss i a))

def Exposed (i : Input) :=
  i.pada = true ∧ ∀ a, i.ending = some a →
    a.tense = .imperfect ∧ a.slot.count = .one ∧ (Phone.p i.last).hal = true

theorem residue (a : WeakGrade.Address) :
    ((EndPerson.identity (original a) = .ti ∨ EndPerson.identity (original a) = .si) ∧
      ((current a).headD (.p .a)).hal = true ∧ (current a).tail = []) ↔
      a.tense = .imperfect ∧ a.slot.count = .one := by
  obtain ⟨t,⟨r,n⟩⟩ := a
  cases t <;> cases r <;> cases n <;> decide

theorem exposed_iff (i : Input) : exposed i = true ↔ Exposed i := by
  cases e : i.ending with
  | none => simp [exposed,Exposed,e]
  | some a =>
    have ne : EndPerson.identity (original a) ≠ .su := by
      cases original a <;> decide
    simp only [exposed,Exposed,e,Bool.and_eq_true,WeakGrade.validate_iff,
      WeakGrade.ending_iff,LexicalChanges.exactEnding.iff_spec,LexicalChanges.EndingLoss,
      loss,ne,false_and,false_or,true_and,and_true,Option.some.injEq]
    simp only [forall_eq',and_assoc]
    rw [← and_assoc (a := a.tense = .imperfect),← residue]
    exact and_congr_right fun _ => by
      simp only [and_assoc]
      exact ⟨fun ⟨a1,b,c,d⟩ => ⟨a1,c,d,b⟩,fun ⟨a1,c,d,b⟩ => ⟨a1,b,c,d⟩⟩

theorem exposed_history (i : Input) (h : Exposed i)
    (a : WeakGrade.Address) (ha : i.ending = some a) :
    (a.slot.row = .third ∧ current a = [.p .t] ∧ history i = .tip) ∨
    (a.slot.row = .second ∧ current a = [.p .s] ∧ history i = .sip) := by
  obtain ⟨t,⟨r,n⟩⟩ := a
  have e := h.2 _ ha
  simp only [history,ha,Option.map_some,Option.getD_some]
  change t = .imperfect ∧ n = .one ∧ _ at e
  obtain ⟨rfl,rfl,_⟩ := e
  cases r <;> decide

/-! ## Resolve the substitutions before applying external contact -/

inductive Exit where | ru | repha | dental
  deriving DecidableEq

def final : Exit → WordEndings.Final
  | .ru => .ru
  | .repha => .plain .r
  | .dental => .plain .d

def site (i : Input) (x : Exit) : WordEndings.EndSite :=
  ⟨i.key,i.last,i.pada,i.vedic,final x⟩

def special (i : Input) (x : Exit) :=
  let s := site i x
  let p : WordEndings.Personal := ⟨s,history i,i.ofRoot⟩
  if history i == .other then
    WordEndings.threeR s || WordEndings.utterance ⟨s,i.indeclinable,i.midSpace⟩ ||
    WordEndings.fourD s
  else WordEndings.third p || WordEndings.second .s p || WordEndings.second .d p

def ordinary (i : Input) (x : Exit) :=
  let b := (Ru.spell (body i)).toList
  (i.last == .s && x == .ru && Pause.ruRun ⟨b,'s',i.pada,(b,.ru)⟩) ||
  (i.last == .d && x == .dental)

def Alternate (i : Input) :=
  history i = .other ∧ i.vedic = true ∧ i.last = .s ∧
    (i.key = "amnas" ∨ i.key = "ūdhas" ∨ i.key = "avas" ∨
     (i.key = "bhuvas" ∧ i.indeclinable = true ∧ i.midSpace = true))

def Fixed (i : Input) :=
  (history i = .other ∧
    (((i.key = "vasu" ∨ i.key = "sraṃs" ∨ i.key = "dhvaṃs") ∧ i.last = .s) ∨
      (i.key = "anaḍuh" ∧ i.last = .h))) ∨
  (history i = .tip ∧ i.last = .s ∧ i.key ≠ "asti")

def Personal (i : Input) :=
  history i = .sip ∧ i.ofRoot = true ∧ (i.last = .s ∨ i.last = .d)

def Proposal (i : Input) (x : Exit) :=
  (Alternate i ∧ (x = .ru ∨ x = .repha)) ∨ (Fixed i ∧ x = .dental) ∨
  (Personal i ∧ (x = .ru ∨ x = .dental))

theorem special_iff (i : Input) (x : Exit) (h : Exposed i) :
    special i x = true ↔ Proposal i x := by
  have p := h.1
  cases e : history i <;> cases x <;>
    simp [special,e,site,final,WordEndings.exactThreeR.iff_spec,
      WordEndings.exactUtterance.iff_spec,WordEndings.exactFourD.iff_spec,
      WordEndings.exactThird.iff_spec,WordEndings.exactSecondS.iff_spec,
      WordEndings.exactSecondD.iff_spec,WordEndings.ThreeRSpec,
      WordEndings.UtteranceSpec,WordEndings.FourDSpec,WordEndings.BothR,
      WordEndings.ThirdSpec,WordEndings.SecondSpec,p,Proposal,Alternate,Fixed,
      Personal,and_or_left,or_assoc]

theorem ordinary_iff (i : Input) (x : Exit) (h : Exposed i) :
    ordinary i x = true ↔ (i.last = .s ∧ x = .ru) ∨ (i.last = .d ∧ x = .dental) := by
  simp [ordinary,Pause.exactRu.iff_spec,Pause.Ru,h.1]

def exits : List Exit := [.ru,.repha,.dental]
def proposals (i : Input) := exits.filter (special i)

def choose (i : Input) :=
  if (proposals i).isEmpty then exits.filter (ordinary i) else proposals i

def Specific (i : Input) := Alternate i ∨ Fixed i ∨ Personal i

def Choice (i : Input) (x : Exit) :=
  Proposal i x ∨ (¬Specific i ∧
    ((i.last = .s ∧ x = .ru) ∨ (i.last = .d ∧ x = .dental)))

theorem proposals_iff (i : Input) (x : Exit) (h : Exposed i) :
    x ∈ proposals i ↔ Proposal i x := by
  have listed : x ∈ exits := by cases x <;> decide
  rw [proposals,List.mem_filter,and_iff_right listed,special_iff i x h]

theorem absence (i : Input) (h : Exposed i) :
    (proposals i).isEmpty = true ↔ ¬Specific i := by
  rw [List.isEmpty_iff]
  constructor
  · intro e s
    have n (x : Exit) (p : Proposal i x) : False := by
      have m := (proposals_iff i x h).mpr p
      simp [e] at m
    rcases s with a|d|r
    · exact n .ru (.inl ⟨a,.inl rfl⟩)
    · exact n .dental (.inr (.inl ⟨d,rfl⟩))
    · exact n .ru (.inr (.inr ⟨r,.inl rfl⟩))
  · intro n
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x m
    rcases (proposals_iff i x h).mp m with ⟨a,_⟩|⟨d,_⟩|⟨r,_⟩
    · exact n (.inl a)
    · exact n (.inr (.inl d))
    · exact n (.inr (.inr r))

-- connects: Panini.Certified.Pause | Panini.Certified.WordEndings | choose_iff | The ordinary s substitution applies only in the absence of a successful lexical or personal prescription.
theorem choose_iff (i : Input) (x : Exit) (h : Exposed i) : x ∈ choose i ↔ Choice i x := by
  have listed : x ∈ exits := by cases x <;> decide
  by_cases s : Specific i
  · rw [choose,if_neg (mt (absence i h).mp (fun n => n s)),proposals_iff i x h]
    simp [Choice,s]
  · have n : ¬Proposal i x := by
      intro p
      rcases p with ⟨r,_⟩|⟨d,_⟩|⟨k,_⟩
      · exact s (.inl r)
      · exact s (.inr (.inl d))
      · exact s (.inr (.inr k))
    rw [choose,if_pos ((absence i h).mpr s),List.mem_filter,and_iff_right listed,
      ordinary_iff i x h]
    simp [Choice,s,n]

theorem repha_iff (i : Input) : Choice i .repha ↔ Alternate i := by
  simp [Choice,Proposal]

theorem ru_of_repha (i : Input) (h : Choice i .repha) : Choice i .ru :=
  .inl (.inl ⟨(repha_iff i).mp h,.inl rfl⟩)

theorem supported (i : Input) :
    (∃ x, Choice i x) ↔ i.last = .s ∨ i.last = .d ∨ Fixed i := by
  constructor
  · rintro ⟨x,(⟨r,_⟩|⟨d,_⟩|⟨k,_⟩)|⟨_,⟨s,_⟩|⟨d,_⟩⟩⟩
    · exact .inl r.2.2.1
    · exact .inr (.inr d)
    · exact k.2.2.imp_right Or.inl
    · exact .inl s
    · exact .inr (.inl d)
  · intro e
    by_cases s : Specific i
    · rcases s with r|d|k
      · exact ⟨.ru,.inl (.inl ⟨r,.inl rfl⟩)⟩
      · exact ⟨.dental,.inl (.inr (.inl ⟨d,rfl⟩))⟩
      · exact ⟨.ru,.inl (.inr (.inr ⟨k,.inl rfl⟩))⟩
    · rcases e with a|b|d
      · exact ⟨.ru,.inr ⟨s,.inl ⟨a,rfl⟩⟩⟩
      · exact ⟨.dental,.inr ⟨s,.inr ⟨b,rfl⟩⟩⟩
      · exact (s (.inr (.inl d))).elim

/-! ## The actual contact, including pause -/

def stops : Form := [.p .g,.p .gh,.p .d,.p .dh,.p .b,.p .bh]

def inside (i : Input) :=
  match i.right with
  | [] => true
  | y :: _ => (y == Phone.p .a || stops.contains y) &&
      (!(choose i).contains .ru || i.before == Phone.p .a)

def Window (i : Input) :=
  match i.right with
  | [] => True
  | y :: _ => (y = Phone.p .a ∨ y ∈ stops) ∧ (Choice i .ru → i.before = Phone.p .a)

theorem inside_iff (i : Input) (h : Exposed i) :
    inside i = true ↔ Window i := by
  cases e : i.right with
  | nil => simp [inside,Window,e]
  | cons y ys =>
    simp only [inside,Window,e,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
      List.contains_iff_mem,Bool.not_eq_true',Bool.eq_false_iff,Ne,choose_iff i _ h]
    by_cases a : Choice i .ru <;> simp [a]

def Domain (i : Input) :=
  Exposed i ∧ Window i ∧ (i.last = .s ∨ i.last = .d ∨ Fixed i)

/-- Use the right lexical key for inflected forms. If the caller has
no separate key, use the surface spelling. Site.recital still computes
the following sound from the actual phones. -/
def across (i : Input) : Ru.Site :=
  let f := if i.vedic then i.recital else {}
  {body := Ru.spell i.front, right := i.right,
   context := {f with left := i.key, right := if f.right = "" then Ru.spell i.right else f.right}}

theorem inflected_key (i : Input) (v : i.vedic = true) (k : i.recital.right ≠ "") :
    (across i).recital.right = i.recital.right ∧
    (across i).recital.afterA = i.right.tail.head?.map Phone.radical := by
  simp [across,Ru.Site.recital,v,k]

def onset (i : Input) (x : Exit) (y : Phone) : Hiatus.RSite :=
  let next : Hiatus.Letter := {value := some y}
  ⟨{value := some i.before},{x := Hiatus.lit .r,y := next,out := .replace [Hiatus.lit .u,next]},
    if x == .ru then .ru else .other⟩

def vocalize (i : Input) (x : Exit) (y : Phone) :=
  Hiatus.substitute Hiatus.atShort (onset i x y) ||
    Hiatus.substitute Hiatus.hash (onset i x y)

theorem vocalize_iff (i : Input) (x : Exit) (y : Phone) (h : y = Phone.p .a ∨ y ∈ stops) :
    vocalize i x y = true ↔ i.before = Phone.p .a ∧ x = .ru := by
  have ok : Hiatus.ShortA {value := some y} ∨ Hiatus.Hash {value := some y} := by
    simp only [stops,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Hiatus.ShortA,Hiatus.Hash,Phone.radical]
  have step : Hiatus.RuSpec (onset i x y) ↔ i.before = Phone.p .a ∧ x = .ru := by
    cases x <;> simp [Hiatus.RuSpec,Hiatus.ShortA,onset,Hiatus.lit]
  rw [vocalize,Bool.or_eq_true,Hiatus.exactRuA.iff_spec,Hiatus.exactRuHash.iff_spec,
    Hiatus.RuA,Hiatus.RuHash,← and_or_left,step]
  exact and_iff_left ok

def line (i : Input) (x : Exit) :=
  let b := (Ru.spell (body i)).toList
  Pause.visargaRun ⟨b,if x == .ru then .ru else .r,.pause,b ++ ['ḥ']⟩

def atRest (i : Input) (x : Exit) : List String :=
  let b := Ru.spell (body i)
  if x == .dental then
    ([Sound.d,.t].filter fun z => ConsonantChoice.pause {x := .d,out := z}).map
      fun z => b ++ Ru.spell [.p z]
  else if line i x then [b ++ "ḥ"] else []

def voiced (ys : Form) :=
  ConsonantChoice.beforeVoiced {x := .d,right := ys.map Phone.radical,out := .d}

def finish (i : Input) (x : Exit) : List String :=
  let b := Ru.spell (body i)
  let r := Ru.spell i.right
  match i.right with
  | [] => atRest i x
  | y :: _ =>
    if x == .dental then
      if y == Phone.p .a || voiced i.right then [b ++ "d" ++ r] else []
    else if vocalize i x y then (Ru.afterU (across i)).map (Ru.write (across i))
    else [b ++ "r" ++ r]

/-- Use the second phone of the actual right word for the verse test.
The v and y exceptions may prevent a normally obligatory protection. -/
def remaining (i : Input) :=
  if i.right.head? = some (Phone.p .a) ∧ (Ru.blockers (across i).recital).isEmpty = true
  then i.right.tail else i.right

def connected (i : Input) : Exit → String
  | .ru => Ru.spell i.front ++ ("o" ++ Ru.spell (remaining i))
  | .repha => Ru.spell (body i) ++ "r" ++ Ru.spell i.right
  | .dental => Ru.spell (body i) ++ "d" ++ Ru.spell i.right

def paused (i : Input) (x : Exit) :=
  let b := Ru.spell (body i)
  if x = .dental then [b ++ "d",b ++ "t"] else [b ++ "ḥ"]

theorem pause_eq (i : Input) (x : Exit) : atRest i x = paused i x := by
  have v (a : Exit) : line i a = true := by
    rw [line,Pause.exactVisarga.iff_spec]
    cases a <;> simp [Pause.Visarga,Pause.Environment]
  have both (out : Sound) : ConsonantChoice.pause {x := .d,out := out} = true ↔
      out = .d ∨ out = .t := by
    rw [ConsonantChoice.exactPause.iff_spec]
    simp [ConsonantChoice.PauseSpec,← ConsonantChoice.car_iff,
      show ConsonantChoice.car .d = some .t by decide]
  cases x <;> simp [atRest,paused,v,List.filter_cons,both]
  exact ⟨rfl,rfl⟩

theorem direct (y : Phone) (ys : Form) (h : y ∈ stops) :
    voiced (y :: ys) = true := by
  rw [voiced,ConsonantChoice.exactBeforeVoiced.iff_spec]
  refine ⟨⟨y.radical,_,rfl,?_⟩,(ConsonantChoice.voice_iff ..).mp rfl⟩
  simp only [stops,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem after_grade (i : Input) :
    (Ru.afterU (across i)).map (Ru.write (across i)) = [connected i .ru] := by
  rw [Ru.after_u]
  have onset_eq : (across i).onset = i.right.head? := rfl
  by_cases a : i.right.head? = some (Phone.p .a)
  · cases e : (Ru.blockers (across i).recital).isEmpty <;>
      simp [onset_eq,a,Ru.elision,e,connected,remaining,Ru.write] <;> rfl
  · simp [onset_eq,a,connected,remaining,Ru.write]
    rfl

-- connects: Panini.Certified.Hiatus | Panini.Certified.Sandhi | connected_eq | Only the ru exit supplies u to the two mergers. The plain repha takes neither.
theorem connected_eq (i : Input) (x : Exit) (w : Window i) (c : Choice i x)
    (n : i.right ≠ []) : finish i x = [connected i x] := by
  cases e : i.right with
  | nil => contradiction
  | cons y ys =>
    rw [Window,e] at w
    have h : y = Phone.p .a ∨ y ∈ stops := w.1
    have next : (y == Phone.p .a || voiced i.right) = true := by
      rw [Bool.or_eq_true,beq_iff_eq,e]
      exact h.imp_right (direct y ys)
    cases x with
    | dental =>
      unfold finish
      rw [e] at next
      simp [e,next,connected]
    | repha =>
      have k : vocalize i .repha y ≠ true := by simp [Ne,vocalize_iff _ _ _ h]
      simp [finish,e,k,connected]
    | ru =>
      have k := (vocalize_iff i .ru y h).mpr ⟨w.2 c,rfl⟩
      simp [finish,e,k,after_grade]

def Absorb (i : Input) :=
  i.right.head? = some (Phone.p .a) ∧ ∀ g, ¬Ru.Reason (across i).recital g

/-- This relation tests lexical protection and the actual string on
each branch. The incoming vowel survives when protected. -/
def Sounding (i : Input) (x : Exit) (z : String) :=
  let b := Ru.spell (body i)
  let v := Ru.spell i.front
  let w := Ru.spell i.right
  (i.right = [] ∧
    ((x = .dental ∧ (z = b ++ "d" ∨ z = b ++ "t")) ∨
     ((x = .ru ∨ x = .repha) ∧ z = b ++ "ḥ"))) ∨
  (i.right ≠ [] ∧
    ((x = .dental ∧ z = b ++ "d" ++ w) ∨
     (x = .repha ∧ z = b ++ "r" ++ w) ∨
     (x = .ru ∧
       ((Absorb i ∧ z = v ++ ("o" ++ Ru.spell i.right.tail)) ∨
        (¬Absorb i ∧ z = v ++ ("o" ++ w))))))

theorem finish_iff (i : Input) (x : Exit) (z : String) (w : Window i) (c : Choice i x) :
    z ∈ finish i x ↔ Sounding i x z := by
  by_cases n : i.right = []
  · have e : finish i x = paused i x := by
      unfold finish
      rw [n]
      exact pause_eq i x
    rw [e]
    cases x <;> simp [Sounding,n,paused]
  · rw [connected_eq i x w c n,List.mem_singleton]
    have absorb : (i.right.head? = some (Phone.p .a) ∧
        (Ru.blockers (across i).recital).isEmpty = true) ↔ Absorb i := by
      rw [Ru.clear,Absorb]
    cases x <;> by_cases a : Absorb i <;>
      simp [Sounding,n,connected,remaining,absorb,a,-List.isEmpty_iff]

def run (i : Input) : List (Exit × String) :=
  if exposed i && inside i then
    (choose i).flatMap fun x => (finish i x).map (Prod.mk x)
  else []

def Reading (i : Input) (x : Exit) (z : String) :=
  Exposed i ∧ Window i ∧ Choice i x ∧ Sounding i x z

-- connects: Panini.Certified.LexicalChanges | Panini.Certified.WordEndings | exact_run | Only actual loss of a consonantal ti or si can expose the personal edge to the d and ru prescriptions.
-- connects: Panini.Certified.WordEndings | Panini.Certified.Hiatus | exact_run | Connect each competing replacement to its actual left quantity and the next onset, retaining the origin of both r sounds.
-- connects: Panini.Certified.WordEndings | Panini.Certified.ConsonantChoice | exact_run | Continue d through voiced contact and optional pausal devoicing.
theorem exact_run (i : Input) (x : Exit) (z : String) :
    (x,z) ∈ run i ↔ Reading i x z := by
  by_cases e : Exposed i
  · by_cases w : Window i
    · have a : (exposed i && inside i) = true :=
        by rw [Bool.and_eq_true,exposed_iff,inside_iff i e]; exact ⟨e,w⟩
      rw [run,if_pos a]
      simp only [List.mem_flatMap,List.mem_map,choose_iff i _ e,Prod.mk.injEq,
        Reading,e,w,true_and]
      constructor
      · rintro ⟨x,c,y,h,rfl,rfl⟩
        exact ⟨c,(finish_iff i _ _ w c).mp h⟩
      · rintro ⟨c,s⟩
        exact ⟨x,c,z,(finish_iff i _ _ w c).mpr s,rfl,rfl⟩
    · simp [run,exposed_iff,e,inside_iff i e,w,Reading]
  · simp [run,exposed_iff,e,Reading]

theorem continues (i : Input) (x : Exit) (e : Exposed i) (w : Window i) (c : Choice i x) :
    ∃ z, (x,z) ∈ run i := by
  have member : ∃ z, z ∈ finish i x := by
    by_cases n : i.right = []
    · have p : finish i x = paused i x := by unfold finish; rw [n]; exact pause_eq i x
      rw [p]
      cases x <;> simp [paused]
    · rw [connected_eq i x w c n]
      exact ⟨_,List.mem_cons_self⟩
  obtain ⟨z,h⟩ := member
  exact ⟨z,(exact_run ..).mpr ⟨e,w,c,(finish_iff i x z w c).mp h⟩⟩

theorem progress (i : Input) : Domain i ↔ ∃ x z, Reading i x z := by
  constructor
  · rintro ⟨e,w,h⟩
    obtain ⟨x,c⟩ := (supported i).mpr h
    obtain ⟨z,k⟩ := continues i x e w c
    exact ⟨x,z,(exact_run ..).mp k⟩
  · rintro ⟨x,_,e,w,c,_⟩
    exact ⟨e,w,(supported i).mp ⟨x,c⟩⟩

def pass : Pass Input Exit String := ⟨Domain,Reading,run,exact_run,progress⟩

/-! ## What can be recovered without the morphological trace? -/

theorem joined_iff (i : Input) (x : Exit) (z : String) (n : i.right ≠ []) :
    (x,z) ∈ run i ↔ Exposed i ∧ Window i ∧ Choice i x ∧ z = connected i x := by
  rw [exact_run,Reading]
  refine and_congr_right fun _ => and_congr_right fun w => and_congr_right fun c => ?_
  rw [← finish_iff i x z w c,connected_eq i x w c n,List.mem_singleton]

private theorem spells_a (i : Input) (a : i.before = Phone.p .a) :
    Ru.spell (body i) = Ru.spell i.front ++ "a" := by
  rw [body,a,Ru.spell,List.map_append,Grammar.Phonemes.spell_append]
  rfl

private theorem separate (i : Input) (x y : Exit) (a : i.before = Phone.p .a)
    (e : connected i x = connected i y) : x = y := by
  have k := congrArg String.data e
  cases x <;> cases y <;> first | rfl |
    simp [connected,spells_a i a,String.data_append,show "a".data = ['a'] from rfl,
      show "r".data = ['r'] from rfl,show "d".data = ['d'] from rfl,
      show "o".data = ['o'] from rfl] at k

/-- The same heard string at the same connected site identifies the
actual substitution even in the protected reading of o + a. -/
theorem recover (i : Input) (x y : Exit) (z : String) (n : i.right ≠ [])
    (u : (x,z) ∈ run i) (v : (y,z) ∈ run i) : x = y := by
  obtain ⟨_,w,h,hx⟩ := (joined_iff i x z n).mp u
  obtain ⟨_,_,k,hy⟩ := (joined_iff i y z n).mp v
  by_cases r : Choice i .ru
  · have a : i.before = Phone.p .a := by
      cases e : i.right with
      | nil => contradiction
      | cons p ps =>
        rw [Window,e] at w
        exact w.2 r
    exact separate i x y a (hx.symm.trans hy)
  · have only (t : Exit) (c : Choice i t) : t = .dental := by
      cases t with
      | dental => rfl
      | ru => exact (r c).elim
      | repha => exact (r (ru_of_repha i c)).elim
    exact (only x h).trans (only y k).symm

private theorem breath_ne_stop (s : String) :
    s ++ "ḥ" ≠ s ++ "d" ∧ s ++ "ḥ" ≠ s ++ "t" := by
  constructor <;> intro e <;> have h := congrArg String.data e <;>
    simp [String.data_append,show "ḥ".data = ['ḥ'] from rfl,
      show "d".data = ['d'] from rfl,show "t".data = ['t'] from rfl] at h

/-- Exactly the two Vedic alternatives can be erased by realization,
and only at pause. The two pause outputs of d share one origin. -/
theorem ambiguity_iff (i : Input) :
    (∃ x y z, (x,z) ∈ run i ∧ (y,z) ∈ run i ∧ x ≠ y) ↔
      Exposed i ∧ i.right = [] ∧ Alternate i := by
  constructor
  · rintro ⟨x,y,z,h,k,ne⟩
    have n : i.right = [] := Classical.byContradiction fun a => ne (recover i x y z a h k)
    obtain ⟨e,_,cx,sx⟩ := (exact_run ..).mp h
    obtain ⟨_,_,cy,sy⟩ := (exact_run ..).mp k
    refine ⟨e,n,(repha_iff i).mp ?_⟩
    have b := breath_ne_stop (Ru.spell (body i))
    cases x <;> cases y <;> first | exact (ne rfl).elim | exact cx | exact cy |
      simp [Sounding,n] at sx sy
    · rw [sx] at sy
      exact (sy.elim b.1 b.2).elim
    · rw [sy] at sx
      exact (sx.elim b.1 b.2).elim
  · rintro ⟨e,n,a⟩
    have w : Window i := by simp [Window,n]
    have c := (repha_iff i).mpr a
    refine ⟨.ru,.repha,Ru.spell (body i) ++ "ḥ",
      (exact_run ..).mpr ⟨e,w,ru_of_repha i c,?_⟩,
      (exact_run ..).mpr ⟨e,w,c,?_⟩,by decide⟩ <;> simp [Sounding,n]

theorem from_d (i : Input) (x : Exit) (h : i.last = .d) :
    Choice i x ↔ x = .dental ∨ (x = .ru ∧ history i = .sip ∧ i.ofRoot = true) := by
  cases x <;> cases a : history i <;> cases r : i.ofRoot <;>
    simp [Choice,Specific,Proposal,Alternate,Fixed,Personal,h,a,r]

theorem history_iff (i : Input) (h : Exposed i) :
    history i = .sip ↔ ∃ a, i.ending = some a ∧ a.slot.row = .second := by
  cases e : i.ending with
  | none => simp [history,e]
  | some a =>
    change history i = .sip ↔ ∃ b, some a = some b ∧ b.slot.row = .second
    rcases exposed_history i h a e with ⟨row,_,k⟩|⟨row,_,k⟩ <;> simp [row,k]

private theorem output_iff (i : Input) (z : String) :
    z ∈ pass.outputs i ↔ ∃ x, (x,z) ∈ run i := by
  rw [pass.realizes]
  simp only [pass,exact_run]

/-- With d as input the connected boundary can be read two ways iff
loss exposed the root under the second-person ending. No such inference
from the number of audible outputs is made at pause. -/
theorem two_from_d (i : Input) (h : i.last = .d) (n : i.right ≠ []) :
    (∃ u ∈ pass.outputs i, ∃ v ∈ pass.outputs i, u ≠ v) ↔
      Exposed i ∧ Window i ∧ i.ofRoot = true ∧
        ∃ a, i.ending = some a ∧ a.slot.row = .second := by
  simp only [output_iff]
  constructor
  · rintro ⟨u,⟨x,hx⟩,v,⟨y,hy⟩,ne⟩
    obtain ⟨e,w,a,rfl⟩ := (joined_iff i x u n).mp hx
    obtain ⟨_,_,b,rfl⟩ := (joined_iff i y v n).mp hy
    refine ⟨e,w,?_⟩
    rw [← history_iff i e]
    rcases (from_d i x h).mp a with rfl|⟨_,p,r⟩
    · rcases (from_d i y h).mp b with rfl|⟨_,p,r⟩
      · exact (ne rfl).elim
      · exact ⟨r,p⟩
    · exact ⟨r,p⟩
  · rintro ⟨e,w,r,p⟩
    have a := (from_d i .ru h).mpr (.inr ⟨rfl,(history_iff i e).mpr p,r⟩)
    have b := (from_d i .dental h).mpr (.inl rfl)
    obtain ⟨u,hu⟩ := continues i _ e w a
    obtain ⟨v,hv⟩ := continues i _ e w b
    refine ⟨u,⟨.ru,hu⟩,v,⟨.dental,hv⟩,?_⟩
    intro eq
    subst v
    exact (by decide : Exit.ru ≠ .dental) (recover i _ _ u n hu hv)

/-! ## Worked boundaries

Use the owners and contrasts of Certified.WordEndings. Continuations
and changes of one feature at a time are test inputs. The empty list
denotes a boundary outside this pass. -/

private def deva : Form := [.p .d,.p .e,.p .v,.p .a]
private def asti : Form := [.p .a,.p .s,.p .t,.p .i]
private def verse : Ru.Recital := {leftQuarter := some 1,rightQuarter := some 1}

private def avas : Input :=
  {key := "avas",front := [.p .a,.p .v],before := .p .a,last := .s,
    vedic := true,right := deva}

theorem vedic_controls :
    run avas = [(.ru,"avodeva"),(.repha,"avardeva")] ∧
    run {avas with vedic := false} = [(.ru,"avodeva")] ∧
    run {avas with right := []} = [(.ru,"avaḥ"),(.repha,"avaḥ")] ∧
    run {avas with right := asti} = [(.ru,"avosti"),(.repha,"avarasti")] ∧
    run {avas with right := asti,recital := verse} =
      [(.ru,"avoasti"),(.repha,"avarasti")] := by decide

private def ange : Input :=
  {key := "devas",front := [.p .d,.p .e,.p .v],before := .p .a,last := .s,vedic := true,
   right := [.p .a,.p .«ṅ»,.p .g,.p .e],recital := {yajus := true,right := "aṅga",tone := .high}}

private def avratas : Input :=
  {ange with
   right := [.p .a,.p .v,.p .r,.p .a,.p .t,.aa,.p .s],
   recital := {verse with right := "avrata"}}

theorem inflected_controls :
    Ru.blockers (across ange).recital = [.limb] ∧
    run ange = [(.ru,"devoaṅge")] ∧
    run {ange with recital := {ange.recital with right := ""}} = [(.ru,"devoṅge")] ∧
    Ru.blockers (across avratas).recital = [.seven] ∧
    run avratas = [(.ru,"devoavratās")] ∧
    run {avratas with recital := verse} = [(.ru,"devovratās")] ∧
    run {avratas with vedic := false} = [(.ru,"devovratās")] := by decide

private def bhuvas : Input :=
  {avas with
    key := "bhuvas",front := [.p .bh,.p .u,.p .v],indeclinable := true,midSpace := true}

theorem utterance_controls :
    run bhuvas = [(.ru,"bhuvodeva"),(.repha,"bhuvardeva")] ∧
    run {bhuvas with indeclinable := false} = [(.ru,"bhuvodeva")] ∧
    run {bhuvas with midSpace := false} = [(.ru,"bhuvodeva")] ∧
    run {bhuvas with pada := false} = [] ∧
    run {bhuvas with right := [.p .k]} = [] := by decide

private def vidvas : Input :=
  {key := "vasu",front := [.p .v,.p .i,.p .d,.p .v],before := .p .a,last := .s,
    right := deva}

private def anaduh : Input :=
  {key := "anaḍuh",front := [.p .a,.p .n,.p .a,.p .«ḍ»],before := .p .u,last := .h}

theorem constituent_controls :
    run vidvas = [(.dental,"vidvaddeva")] ∧
    run {vidvas with key := "other"} = [(.ru,"vidvodeva")] ∧
    run anaduh = [(.dental,"anaḍud"),(.dental,"anaḍut")] ∧
    run {anaduh with right := deva} = [(.dental,"anaḍuddeva")] ∧
    run {anaduh with front := anaduh.front ++ [.p .v],before := .aa,last := .n} =
      [] := by decide

private def abhinad : Input :=
  {key := "bhid",front := [.p .a,.p .bh,.p .i,.p .n],before := .p .a,last := .d,
    ending := some ⟨.imperfect,⟨.second,.one⟩⟩,ofRoot := true,right := deva}

theorem personal_controls :
    run abhinad = [(.ru,"abhinodeva"),(.dental,"abhinaddeva")] ∧
    run {abhinad with right := []} =
      [(.ru,"abhinaḥ"),(.dental,"abhinad"),(.dental,"abhinat")] ∧
    run {abhinad with ofRoot := false} = [(.dental,"abhinaddeva")] ∧
    run {abhinad with ending := some ⟨.imperfect,⟨.third,.one⟩⟩} =
      [(.dental,"abhinaddeva")] ∧
    run {abhinad with ending := some ⟨.present,⟨.second,.one⟩⟩} = [] ∧
    run {abhinad with ending := some ⟨.imperfect,⟨.second,.two⟩⟩} = [] := by decide

private def acakas : Input :=
  {abhinad with
    key := "cakās",front := [.p .a,.p .c,.p .a,.p .k],
    before := .aa,last := .s,right := []}

theorem second_against_third :
    run acakas = [(.ru,"acakāḥ"),(.dental,"acakād"),(.dental,"acakāt")] ∧
    run {acakas with ending := some ⟨.imperfect,⟨.third,.one⟩⟩} =
      [(.dental,"acakād"),(.dental,"acakāt")] := by decide

end Panini.Whole.BeforeContact
