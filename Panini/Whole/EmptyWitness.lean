import Panini.Derivation.ZeroNouns
import Panini.Whole.FinalLoss
import Panini.Certified.FinalConsonants
import Panini.Certified.ConsonantChoice

/-!
# The two nominatives of Vedic havya + vah

The Kāśikā on 3.2.66 gives *agniś ca havyavāhanaḥ* and then, after
*anantaḥpādam iti kim?*, *havyavāḍagnir ajaraḥ pitā naḥ*. Nyāsa's final
sentence restores ṇvi by 3.2.64 in the latter example. This agrees with
ZeroNouns.vah_split on this pair. The endpoint here is the left word as
pronounced at the seam. The example before a has ḍ, not pausal ṭ.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.64.htm

Kāśikā 6.1.68 on singleton su after a consonant, 8.2.31 on h at a
word end (also praṣṭhavāṭ), 8.2.39 on jaś and 8.4.55 on contact with
khar. On the other route use ru and the pause reading of 8.3.15.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.31.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.39.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.55.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.15.htm

Assume an unprefixed masculine agent with the object havya, nominative
assigned. Input words are exactly the rest of this ṛk pāda, with a
segmented onset each. Assume a pause at the end of the pāda and otherwise
contact with short a, i, u or unaspirated k, p. We keep only the singular
column and the regular su route, without alternate Vedic endings, accent,
optional copying or changes to the following word. A same-pāda p onset
is a prediction from the contact rules, not another quotation.

OfferingKrt stops at the uninflected stem. FinalLoss supplies the su
analysis and pause operation, independently of its own kvip roots.
HardenStem uses d-initial roots with aspiration transfer. Here it is
ordinary h of vah, exposed by su loss inside a metrical pāda.
-/

namespace Panini.Whole.EmptyWitness
open Batch Certified Integration Derivation.ZeroNouns
open B042 (Register)
open FinalLoss (Edge text)
open FinalConsonants (hActions test)
open ConsonantChoice (voice car hardContact)

abbrev Word := Sound × String

structure Input where
  register : Register
  count : Nat
  rest : List Word

def spelling (w : Word) := text [.p w.1] ++ w.2

def stems (q : Input) :=
  derive ⟨.vah,.nominal "havya" .object,q.register,q.rest.map spelling⟩

abbrev inner : Reading := ⟨.nvi,"havya","vāh"⟩
abbrev outer : Reading := ⟨.nyut,"havya","vāhana"⟩

theorem selected (q : Input) :
    stems q = if q.register = .ordinary then [] else
      if q.rest = [] then [outer] else [inner] := by
  rw [stems,vah_split]
  have ne : "havya" ∉ lexical := by decide
  simp [ne,inner,outer]

/-! Split the actual second member at its last segment. The small
alphabet is sufficient for both readings, including internal long ā. -/

def phone : Char → Option B126.Phone
  | 'v' => some (.p .v)
  | 'ā' => some .aa
  | 'h' => some (.p .h)
  | 'a' => some (.p .a)
  | 'n' => some (.p .n)
  | _ => none

def inspect (s : String) : Option Edge := do
  let last :: cs := s.data.reverse | none
  return ⟨← cs.reverse.mapM phone, ← phone last⟩

def bare : Edge := ⟨[.p .v,.aa],.p .h⟩
def expanded : Edge := ⟨[.p .v,.aa,.p .h,.p .a,.p .n],.p .a⟩

def drops (e : Edge) := LexicalChanges.loss68 (FinalLoss.ending e .sg)

-- connects: Panini.Whole.FinalLoss | Panini.Certified.LexicalChanges | drops_iff | The singular marker record supplies just s. Only a consonantal edge of the non-feminine stem can remove it.
theorem drops_iff (e : Edge) : drops e = true ↔ e.last.hal = true := by
  rw [drops,LexicalChanges.exactEnding.iff_spec]
  change LexicalChanges.EndingLoss
    ⟨e.left,e.last,.neither,.su,false,.p .s,[],e.left ++ [e.last]⟩ ↔ _
  have hs : B126.Phone.hal (.p .s) = true := by decide
  simp [LexicalChanges.EndingLoss,hs]

def site (e : Edge) (onset : Sound) : FinalConsonants.Site :=
  ⟨⟨e.left.map (Strong.slp ∘ Grammar.Phonemes.from126), B175.code e.last.radical,
    [B175.code onset]⟩, some "vah", true⟩

def grant (e : Edge) (onset z : Sound) :=
  let s := site e onset
  test (hActions .ordinary) ⟨s, FinalConsonants.rewriteAt s.x (B175.code z)⟩

def voiced (e : Edge) (onset : Sound) : Option Sound :=
  if grant e onset .«ḍh» then voice .«ḍh» else none

-- connects: Panini.Certified.FinalConsonants | Panini.Certified.ConsonantChoice | voiced_iff | Vah admits the ordinary ḍh replacement and exposes it to final jaś even before a vowel.
theorem voiced_iff (e : Edge) (onset z : Sound) :
    voiced e onset = some z ↔ B175.code e.last.radical = 'h' ∧ z = .«ḍ» := by
  have ok : FinalConsonants.sourceH .ordinary (site e onset).root
      (B187.nextJhal (site e onset).x.right) := by
    refine ⟨?_,(by decide : some "vah" ≠ some "nah"),
      fun h => (by decide : some "vah" ≠ some "Ah") h.1,?_⟩
    · simp [site,FinalConsonants.optionalRoot]
    · rintro ⟨key,rest,h,k⟩
      have eq : "vah" = key := Option.some.inj h
      subst key
      cases k
  have g : grant e onset .«ḍh» = true ↔ B175.code e.last.radical = 'h' := by
    unfold grant
    dsimp only
    rw [FinalConsonants.exactH.iff_spec]
    exact ⟨fun h => h.1, fun h => ⟨h,.inl rfl,ok,rfl⟩⟩
  have v : voice .«ḍh» = some z ↔ z = .«ḍ» := by
    rw [ConsonantChoice.voice_iff]
    simp [ConsonantChoice.Voice]
  unfold voiced
  split
  · rename_i h
    rw [v,and_iff_right (g.mp h)]
  · rename_i h
    simp [mt g.mpr h]

def Vowel (onset : Sound) := onset = .a ∨ onset = .i ∨ onset = .u
def Stop (onset : Sound) := onset = .k ∨ onset = .p

def inScope (onset : Sound) := [Sound.a,.i,.u,.k,.p].contains onset

def contact (x onset : Sound) : Sound :=
  let target := (car x).getD x
  if hardContact {x := x, right := [onset], out := target} then target else x

theorem contact_grade (onset : Sound) (h : Vowel onset ∨ Stop onset) :
    (Vowel onset ∧ contact .«ḍ» onset = .«ḍ») ∨ (Stop onset ∧ contact .«ḍ» onset = .«ṭ») := by
  have cp : ConsonantChoice.Car .«ḍ» .«ṭ» := (ConsonantChoice.car_iff ..).mp rfl
  change (Vowel onset ∧ (if hardContact {x := .«ḍ»,right := [onset],out := .«ṭ»}
    then Sound.«ṭ» else .«ḍ») = .«ḍ») ∨ (Stop onset ∧
      (if hardContact {x := .«ḍ»,right := [onset],out := .«ṭ»}
        then Sound.«ṭ» else .«ḍ») = .«ṭ»)
  have hard : hardContact {x := .«ḍ»,right := [onset],out := .«ṭ»} = true ↔
      onset ∈ [Sound.kh,.ph,.ch,.«ṭh»,.th,.c,.«ṭ»,.t,.k,.p,.«ś»,.«ṣ»,.s] := by
    rw [ConsonantChoice.exactHard.iff_spec]
    simp [ConsonantChoice.HardContactSpec, cp]
  simp only [hard]
  rcases h with (rfl|rfl|rfl)|(rfl|rfl) <;> simp [Vowel,Stop]

def finish (rest : List Word) (r : Reading) : Option String := do
  let e ← inspect r.second
  if drops e then
    let (onset,_) :: _ := rest | none
    if inScope onset then
      let z ← voiced e onset
      return r.first ++ text (e.left ++ [.p (contact z onset)])
    else none
  else
    if rest.isEmpty then
      return FinalLoss.pause (r.first ++ text (e.sounds ++ FinalLoss.suffix .sg))
    else none

-- connects: Panini.Whole.FinalLoss | Panini.Certified.Pause | at_pause | After an a-final second member, s is retained and becomes a visarga by the ru route.
theorem at_pause : finish [] outer = some "havyavāhanaḥ" := by
  have keep : drops expanded = false := by
    rw [← Bool.not_eq_true,drops_iff]
    decide
  have p : FinalLoss.pause "havyavāhanas" = "havyavāhanaḥ" := by
    apply Eq.symm
    apply (FinalLoss.pause_iff ..).mp
    refine .inr ⟨rfl,("havyavāhana".data,.ru),?_,?_⟩
    · exact (Pause.exactRu.iff_spec _).mp (Pause.ordinary "havyavāhana".data).1
    · exact (Pause.exactVisarga.iff_spec _).mp (Pause.ordinary "havyavāhana".data).2
  unfold finish
  rw [show inspect outer.second = some expanded from rfl]
  simp only [Option.bind_eq_bind,Option.some_bind,keep,Bool.false_eq_true,↓reduceIte]
  exact congrArg some p

def Interior (onset : Sound) (w : String) :=
  (Vowel onset ∧ w = "havyavāḍ") ∨ (Stop onset ∧ w = "havyavāṭ")

-- connects: Panini.Certified.LexicalChanges | Panini.Certified.FinalConsonants | within_iff | Singular su loss makes the h eligible for replacement at a word boundary internal to this pāda.
-- connects: Panini.Certified.FinalConsonants | Panini.Certified.ConsonantChoice | within_iff | The following onset decides whether the voiced retroflex survives.
theorem within_iff (onset : Sound) (tail : String) (xs : List Word) (w : String) :
    finish ((onset,tail)::xs) inner = some w ↔ Interior onset w := by
  have loss := (drops_iff bare).mpr (by decide)
  have v := (voiced_iff bare onset .«ḍ»).mpr ⟨rfl,rfl⟩
  have allowed : inScope onset = true ↔ Vowel onset ∨ Stop onset := by
    simp [inScope,Vowel,Stop,or_assoc]
  unfold finish
  rw [show inspect inner.second = some bare from rfl]
  simp only [Option.bind_eq_bind,Option.some_bind,loss,↓reduceIte,v]
  by_cases b : inScope onset = true
  · rw [if_pos b]
    rcases contact_grade onset (allowed.mp b) with ⟨h,t⟩|⟨h,t⟩
    · have n : ¬ Stop onset := by rcases h with rfl|rfl|rfl <;> simp [Stop]
      simp only [Interior,h,n,false_and,or_false,true_and,t]
      exact (Option.some.injEq "havyavāḍ" w).to_iff.trans eq_comm
    · have n : ¬ Vowel onset := by rcases h with rfl|rfl <;> simp [Vowel]
      simp only [Interior,h,n,false_and,false_or,true_and,t]
      exact (Option.some.injEq "havyavāṭ" w).to_iff.trans eq_comm
  · have n := not_or.mp (mt allowed.mpr b)
    simp [Interior,b,n.1,n.2]

def run (q : Input) : List (Reading × String) :=
  if NumberCase.number? q.count = some .sg then
    (stems q).filterMap fun r => (finish q.rest r).map (r,·)
  else []

def Domain (q : Input) :=
  q.register ≠ .ordinary ∧ q.count = 1 ∧
    match q.rest with
    | [] => True
    | (onset,_)::_ => Vowel onset ∨ Stop onset

def Derives (q : Input) (r : Reading) (w : String) :=
  q.register ≠ .ordinary ∧ q.count = 1 ∧
    match q.rest with
    | [] => r = outer ∧ w = "havyavāhanaḥ"
    | (onset,_)::_ => r = inner ∧ Interior onset w

-- connects: Panini.Derivation.ZeroNouns | Panini.Whole.FinalLoss | run_iff | The same-pāda test chooses the edge presented to marker-stripped su. The result is a pausal visarga or a retroflex stop in contact.
-- connects: Panini.Derivation.ZeroNouns | Panini.Certified.ConsonantChoice | run_iff | Only a nonempty same-pāda continuation can yield the conditioned ḍ or ṭ of this nominative.
theorem run_iff (q : Input) (r : Reading) (w : String) :
    (r,w) ∈ run q ↔ Derives q r w := by
  simp only [run,(NumberCase.count_iff q.count).2.1,selected]
  by_cases n : q.count = 1
  · by_cases h : q.register = .ordinary
    · simp [Derives,h,n]
    rw [if_pos n,if_neg h]
    cases e : q.rest with
    | nil => simp [Derives,n,h,e,at_pause]
    | cons p ps =>
      obtain ⟨onset,t⟩ := p
      simp only [Derives,ne_eq,h,n,e,not_false_eq_true,true_and,List.cons_ne_nil,↓reduceIte,
        List.mem_filterMap,List.mem_singleton,exists_eq_left,Option.map_eq_some',
        Prod.mk.injEq]
      constructor
      · rintro ⟨a,ha,hr,rfl⟩
        exact ⟨hr.symm,(within_iff ..).mp ha⟩
      · rintro ⟨rfl,hw⟩
        exact ⟨w,(within_iff ..).mpr hw,rfl,rfl⟩
  · simp [Derives,n]

theorem progress (q : Input) : Domain q ↔ ∃ r w, Derives q r w := by
  constructor
  · rintro ⟨v,n,h⟩
    cases e : q.rest with
    | nil => exact ⟨outer,_,v,n,by rw [e]; exact ⟨rfl,rfl⟩⟩
    | cons p ps =>
      obtain ⟨onset,t⟩ := p
      rw [e] at h
      rcases h with a|a
      · exact ⟨inner,"havyavāḍ",v,n,by rw [e]; exact ⟨rfl,.inl ⟨a,rfl⟩⟩⟩
      · exact ⟨inner,"havyavāṭ",v,n,by rw [e]; exact ⟨rfl,.inr ⟨a,rfl⟩⟩⟩
  · rintro ⟨r,w,v,n,h⟩
    refine ⟨v,n,?_⟩
    cases e : q.rest with
    | nil => trivial
    | cons p ps =>
      obtain ⟨onset,t⟩ := p
      rw [e] at h
      exact h.2.imp And.left And.left

def grammar : Pass Input Reading String := ⟨Domain,Derives,run,run_iff,progress⟩

theorem productive (q : Input) : Domain q ↔ run q ≠ [] := grammar.productive q

/-- Structural scans of the remaining words and a fixed number of finite
sound tests. The sole stem can contribute at most one nominative. -/
theorem bound (q : Input) : (run q).length ≤ 1 := by
  unfold run
  split
  · apply Nat.le_trans (List.length_filterMap_le ..)
    rw [selected]
    split
    · decide
    · split <;> decide
  · decide

-- connects: Panini.Derivation.ZeroNouns | Panini.Certified.LexicalChanges | readback | On every successful path the absent kṛt ending and the absent nominal s coincide exactly at an interior site.
theorem readback {q : Input} {r : Reading} {w : String} (h : (r,w) ∈ run q) :
    (tail? r.aff = some "" ↔ q.rest ≠ []) ∧
    ((∃ e, inspect r.second = some e ∧ drops e = true) ↔ q.rest ≠ []) ∧
    (w = "havyavāhanaḥ" ↔ q.rest = []) := by
  obtain ⟨_,_,a⟩ := (run_iff ..).mp h
  rw [(zero_iff r.aff).1]
  cases eq : q.rest with
  | nil =>
    rw [eq] at a
    obtain ⟨rfl,rfl⟩ := a
    have p : inspect outer.second = some expanded := rfl
    have k : drops expanded = false := by rw [← Bool.not_eq_true,drops_iff]; decide
    simp [p,k,outer]
  | cons p ps =>
    obtain ⟨onset,t⟩ := p
    rw [eq] at a
    obtain ⟨rfl,a⟩ := a
    have p : inspect inner.second = some bare := rfl
    have d := (drops_iff bare).mpr (by decide)
    rcases a with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [p,d,inner]

def citationEnd : Input := ⟨.mantra,1,[]⟩
def citationMid : Input := ⟨.mantra,1,[(.a,"gniḥ"),(.a,"jaraḥ"),(.p,"itā"),(.n,"aḥ")]⟩

theorem witnessed :
    grammar.outputs citationEnd = ["havyavāhanaḥ"] ∧
    grammar.outputs citationMid = ["havyavāḍ"] := by
  exact ⟨rfl,rfl⟩

theorem prediction :
    grammar.outputs {citationMid with rest := [(.p,"itā")]} = ["havyavāṭ"] := by rfl

theorem controls :
    "havyavāhanaḥ" ∉ grammar.outputs citationMid ∧
    "havyavāṭ" ∉ grammar.outputs citationMid ∧
    "havyavāḍ" ∉ grammar.outputs citationEnd ∧
    run {citationMid with register := .ordinary} = [] ∧
    run {citationMid with count := 2} = [] ∧
    run {citationMid with rest := [(.t,"at")]} = [] := by
  rw [witnessed.1,witnessed.2]
  exact ⟨by decide,by decide,by decide,rfl,rfl,rfl⟩

end Panini.Whole.EmptyWitness
