import Panini.Derivation.RecitedAccent
import Panini.Derivation.Patronymic
import Panini.Whole.TimeWord
import Panini.Certified.ItMarkers
import Panini.Certified.PitchConditions

/-!
# The vowel before tatra or kva

Kāśikā 8.4.66, opening examples gārgyaḥ, vātsyaḥ, and Nyāsa there
identify yañ as the source of the initial high. At 8.4.67 compare
gārgyas tatra, vātsyas tatra with gārgyaḥ kva, vātsyaḥ kva. The last
question there exempts Gārgya, Kāśyapa and Gālava from the prohibition.
Nyāsa identifies first-vowel high from tral and independent svarita from
at. These are examples of *two* words, not a compound or an address.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.66.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.67.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.197.htm

Kāśikā 1.3.4, last sentences, and Nyāsa 5.3.12 on t of kimo 't are
important here. The vibhakti normally protects a final dental, but the
at in this very derivation furnishes a marker. Use the tral alternative
explicitly reported under 5.3.12, as in Whole.TimeWord. The word kutra
occurs there. The paired line gārgyaḥ kutra and its pitches below are
predictions. Sannatara is the further local realization by 1.2.40,
not a spelling or pitch symbol quoted from 8.4.67.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.4.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.10.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.12.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.105.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.40.htm

Use ordinary neutral reference and the coherent kinship data assumed by
Patronymic. Restrict to its single surviving yañ path and masculine nominative
singular with consonantal s supplied. Print the stem as a lexical key.
The two ordinary spatial pronouns are uncompounded. The readings are
distinct pitch windows with or without a break. No general account of
nominal inflection, external consonant sandhi, sentence accent, Vedic
alternatives, or text reconstruction. No pitch or nucleus is an input.

All candidate lists and passes are finite. The ancestry checks traverse
the supplied finite lists. Pitch search tries two marks per actual vowel
and the scan consumes at most four vowels on the licensed domain.
-/

namespace Panini.Whole.PitchWitness
open Batch Certified Derivation RecitedAccent
open B200 (School)
open B132 (Pattern)
open B006 (Surface)

inductive Deixis where
  | distal | question
  deriving DecidableEq

structure Request where
  founder : B007.Family
  family : B071.Family
  genitive : Bool := true
  deixis : Deixis
  cas : B084.Case := .loc
  school : School := .common
  joined : Bool := true

def founder : B007.Family → Patronymic.Founder
  | .garga => .garga
  | .vatsa => .vatsa

def place (d : Deixis) (c : B084.Case) : TimeWord.Request :=
  ⟨match d with | .distal => .tad | .question => .kim, .ordinary, .space c⟩

def Clan (i : Request) :=
  i.genitive = true ∧ Patronymic.eligible i.family .neutral .gotra

def Domain (i : Request) := Clan i ∧ i.cas = .loc

/-! Search both accents at every seat. Use the marker on the actual
ending and its surviving contribution to the sound domain. After the
contraction of kva and a the single shared vowel counts on the suffix
side for the t-it test. -/

def yaSite : ItMarkers.Site :=
  {domain := .affix true false, text := [.c .y, B008.oral .a, .c (.stop .palatal .nasal)],
   pos := 2, span := [.c (.stop .palatal .nasal)]}

def tralSite : ItMarkers.Site :=
  {domain := .affix true true,
   text := [.c (.stop .dental .voiceless), .c .r, B008.oral .a, .c .l],
   pos := 3, span := [.c .l]}

def atSite (o : ItMarkers.Origin) : ItMarkers.Site :=
  {domain := .affix true true, text := [B008.oral .a, .c (.stop .dental .voiceless)],
   pos := 1, span := [.c (.stop .dental .voiceless)], origin := o}

def recorded (x : ItMarkers.Site) : List Char :=
  if ItMarkers.atEnd .mark x then
    match x.span with
    | [.c (.stop .dental .voiceless)] => ['t']
    | [.c (.stop .palatal .nasal)] => ['Y']
    | [.c .l] => ['l']
    | _ => []
  else []

def form (x : ItMarkers.Site) (pre post : String) : AccentBases.Form :=
  {base := pre, ending := post, markers := recorded x, taddhita := true}

def accepts (f : AccentBases.Form) (p : Pattern) :=
  let q : AccentBases.Ask := ⟨f,p⟩
  AccentBases.nasal q || AccentBases.litAccent q || PitchConditions.falling q

def candidates (f : AccentBases.Form) :=
  let seats := AccentBases.word f
  (List.range seats.length).flatMap fun n =>
    [B130.Mark.acute,.falling].map fun m =>
      (B130.place m n seats).map AccentBases.readTone

def vocalize (f : AccentBases.Form) (slp : String) : Option RecitedAccent.Input := do
  let p ← (candidates f).find? (accepts f)
  parse .other slp p

-- connects: Panini.Certified.ItMarkers | Panini.Certified.PitchConditions | exceptional_t | The provenance of a dental on the very same vibhakti decides whether its one surviving vowel can carry the independent fall.
theorem exceptional_t (o : ItMarkers.Origin) (p : Pattern) :
    accepts (form (atSite o) "kv" "a") p = true ↔
      ItMarkers.finalSpec (atSite o) ∧ p = [.svarita] := by
  rw [← ItMarkers.exactFinal.iff_spec]
  simp only [accepts, Bool.or_eq_true, AccentBases.exactNasals.iff_spec,
    AccentBases.exactLit.iff_spec, PitchConditions.exactFalling.iff_spec,
    AccentBases.Nasal, AccentBases.LitAccent, PitchConditions.Falling, form]
  have k : B132.nuclei "kv" = 0 := rfl
  have a : B132.nuclei "a" = 1 := rfl
  by_cases h : ItMarkers.atEnd .mark (atSite o) = true <;>
    simp [recorded,h,k,a,show (atSite o).span = [.c (.stop .dental .voiceless)] from rfl,
      B132.lows]

theorem provenance :
    vocalize (form (atSite .kimAt) "kv" "a") "kva" ≠ none ∧
    vocalize (form (atSite .other) "kv" "a") "kva" = none ∧
    ItMarkers.vetoSpec {atSite .other with effect := .barFinal} := by
  rw [← ItMarkers.exactVeto.iff_spec]
  decide

structure Word where
  key : String
  vowels : RecitedAccent.Input
  deriving DecidableEq

def familyWord (r : Patronymic.Reading) : Option Word := do
  guard (r.path = [.«yañ»])
  let cs := r.stem.toList.map fun c => if c = 'ā' then 'A' else c
  let vs ← vocalize (form yaSite (String.mk cs.dropLast.dropLast) "ya")
    (String.mk cs ++ "s")
  return ⟨r.stem,vs⟩

def names (i : Request) :=
  (Patronymic.derive (founder i.founder) i.family .neutral i.genitive).filterMap familyWord

def adverb (e : TimeWord.Ending) (s w : String) : Option Word := do
  let f ← match e with
    | .tral => some (form tralSite s e.visible)
    | .atSuffix => some (form (atSite .kimAt) (String.mk s.toList.dropLast) e.visible)
    | _ => none
  let vs ← vocalize f w
  return ⟨w,vs⟩

def modifiers (d : Deixis) (c : B084.Case) :=
  (TimeWord.grammar.run (place d c)).filterMap fun ((_,(_,e),s),w) => adverb e s w

/-! The following are the independently expected lexical readings.
They are used only in statements and specifications. -/

def firstVowels : RecitedAccent.Input :=
  [(.other,⟨.a,.long,.udatta,false⟩),(.other,⟨.a,.short,.anudatta,false⟩)]

def firstWord (n : B007.Family) : Word := ⟨B007.patronymic n .gotra,firstVowels⟩

inductive Form where
  | tatra | kva | kutra
  deriving DecidableEq

def regular : Deixis → Form
  | .distal => .tatra
  | .question => .kutra

def Available (d : Deixis) (k : Form) := k = regular d ∨ (d = .question ∧ k = .kva)

def secondWord : Form → Word
  | .tatra => ⟨"tatra",[(.other,⟨.a,.short,.udatta,false⟩),
                        (.other,⟨.a,.short,.anudatta,false⟩)]⟩
  | .kutra => ⟨"kutra",[(.other,⟨.u,.short,.udatta,false⟩),
                        (.other,⟨.a,.short,.anudatta,false⟩)]⟩
  | .kva => ⟨"kva",[(.other,⟨.a,.short,.svarita,false⟩)]⟩

private theorem family_result (n : B007.Family) (d : B071.Designation) :
    familyWord (Patronymic.reference (founder n) d) =
      if d = .gotra then some (firstWord n) else none := by
  cases n <;> cases d <;> decide +kernel

private theorem source_iff (i : Request) (r : Patronymic.Reading) :
    r ∈ Patronymic.derive (founder i.founder) i.family .neutral i.genitive ↔
      ∃ d, r = Patronymic.reference (founder i.founder) d ∧ i.genitive = true ∧
        Patronymic.eligible i.family .neutral d := by
  let n := founder i.founder
  have arises (u : Patronymic.Reading)
      (h : u ∈ Patronymic.derive n i.family .neutral i.genitive) :
      ∃ d, u = Patronymic.reference n d := by
    rw [Patronymic.derive_eq] at h
    split at h
    · obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
      exact ⟨d,rfl⟩
    · contradiction
  constructor
  · intro h
    obtain ⟨d,rfl⟩ := arises r h
    have e := (Patronymic.spelling_iff n n i.family .neutral i.genitive d).mp
      (List.mem_map.mpr ⟨_,h,rfl⟩)
    exact ⟨d,rfl,e.1,e.2.2⟩
  · rintro ⟨d,rfl,g,h⟩
    have e := (Patronymic.spelling_iff n n i.family .neutral i.genitive d).mpr ⟨g,rfl,h⟩
    obtain ⟨u,hu,he⟩ := List.mem_map.mp e
    obtain ⟨k,rfl⟩ := arises u hu
    have eq := ((Patronymic.spelling_injective n n k d).mp he).2
    exact eq ▸ hu

-- connects: Panini.Derivation.Patronymic | Panini.Certified.AccentBases | name_iff | The actual one-layer yañ history gives the first high on the parsed long vowel. An outer phak cannot supply it.
theorem name_iff (i : Request) (w : Word) :
    w ∈ names i ↔ Clan i ∧ w = firstWord i.founder := by
  rw [names,List.mem_filterMap]
  constructor
  · rintro ⟨r,h,e⟩
    obtain ⟨d,rfl,g,a⟩ := (source_iff i r).mp h
    rw [family_result] at e
    split at e
    · rename_i hd
      subst d
      exact ⟨⟨g,a⟩,(Option.some.inj e).symm⟩
    · contradiction
  · rintro ⟨h,rfl⟩
    exact ⟨_,(source_iff i _).mpr ⟨.gotra,rfl,h⟩,family_result i.founder .gotra⟩

private def before : Deixis → String
  | .distal => "ta"
  | .question => "ku"

private theorem location (d : Deixis) (c : B084.Case) (e : TimeWord.Ending) (s w : String) :
    TimeWord.Derives (place d c) e s w ∧ (e = .tral ∨ e = .atSuffix) ↔
    c = .loc ∧ ((e = .tral ∧ s = before d ∧ w = before d ++ "tra") ∨
      (d = .question ∧ e = .atSuffix ∧ s = "kva" ∧ w = "kva")) := by
  cases d <;> cases e <;>
    simp [TimeWord.Derives,place,TimeWord.License,TimeWord.Spatial,TimeWord.Allomorph,
      TimeWord.Kim,TimeWord.spelling,before,and_assoc]
  all_goals
    intro _ hs
    subst s
    rfl

private theorem tral (d : Deixis) :
    adverb .tral (before d) (before d ++ "tra") = some (secondWord (regular d)) := by
  cases d <;> decide +kernel

private theorem atResult : adverb .atSuffix "kva" "kva" = some (secondWord .kva) := by
  decide +kernel

-- connects: Panini.Whole.TimeWord | Panini.Certified.ItMarkers | modifier_iff | Both live locative histories feed their own allomorph, affix and accent to the next word window, including the exceptional at of kim.
theorem modifier_iff (d : Deixis) (c : B084.Case) (v : Word) :
    v ∈ modifiers d c ↔ c = .loc ∧ ∃ k, Available d k ∧ v = secondWord k := by
  rw [modifiers,List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨⟨⟩,⟨p,e⟩,s⟩,w⟩,h,a⟩
    change adverb e s w = some v at a
    have he : e = .tral ∨ e = .atSuffix := by
      cases e <;> simp <;> change none = some v at a <;> contradiction
    have ht := ((TimeWord.trace_iff _ _ _ _ _).mp h).2
    obtain ⟨hc,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩⟩ := (location d c e s w).mp ⟨ht,he⟩
    · rw [tral] at a
      exact ⟨hc,_,.inl rfl,(Option.some.inj a).symm⟩
    · rw [atResult] at a
      exact ⟨hc,.kva,.inr ⟨rfl,rfl⟩,(Option.some.inj a).symm⟩
  · rintro ⟨hc,k,hk,rfl⟩
    have build (e : TimeWord.Ending) (s w : String)
        (h : TimeWord.Derives (place d c) e s w) (a : adverb e s w = some (secondWord k)) :
        ∃ t ∈ TimeWord.grammar.run (place d c),
          (fun ((_,(_,e),s),w) => adverb e s w) t = some (secondWord k) :=
      ⟨(((),((place d c).base,e),s),w),
        (TimeWord.trace_iff _ _ _ _ _).mpr ⟨rfl,h⟩,a⟩
    rcases hk with rfl | ⟨rfl,rfl⟩
    · exact build .tral (before d) (before d ++ "tra")
        ((location _ _ _ _ _).mpr ⟨hc,.inl ⟨rfl,rfl,rfl⟩⟩).1 (tral d)
    · exact build .atSuffix "kva" "kva"
        ((location _ _ _ _ _).mpr ⟨hc,.inr ⟨rfl,rfl,rfl,rfl⟩⟩).1 atResult

/-! The school-sensitive site can be isolated for *any* remaining
material beginning with a high or a fall. The independent right peak
resets the downstream scan regardless of the result at the boundary. -/

def track (s : School) (xs : RecitedAccent.Input) :=
  B006.scan false ((prepared s xs).map Prod.snd)

def middle (s : School) : Surface :=
  if s = .common then .sannatara else .keep .svarita

-- connects: Panini.Derivation.RecitedAccent | Panini.Batch.B200 | boundary | Prepare the actual initial-high family tier before any following peak, preserving the right-hand scan after a school-sensitive site.
theorem boundary (s : School) (v : B006.WordTag × B200.Nucleus)
    (tail : RecitedAccent.Input) (h : v.2.tone = .udatta ∨ v.2.tone = .svarita) :
    track s (firstVowels ++ v :: tail) =
      .keep .udatta :: middle s :: track s (v :: tail) := by
  unfold track
  rw [(alignment s _).2,(alignment s _).2]
  rcases h with h | h <;> cases s <;>
    simp [firstVowels,B200.chant,B200.step,B200.nextTone,h,accent,
      B006.scan,B006.peakNext,middle]

abbrev Pair := Word × Word

structure Result where
  stem : String
  following : String
  lines : List Line
  deriving DecidableEq

def pairs (i : Request) : List Pair :=
  (names i).flatMap fun a => (modifiers i.deixis i.cas).map fun b => (a,b)

def tokens (i : Request) (k : Form) : Pair := (firstWord i.founder,secondWord k)

theorem pair_iff (i : Request) (p : Pair) :
    p ∈ pairs i ↔ Domain i ∧ ∃ k, Available i.deixis k ∧ p = tokens i k := by
  rw [pairs,List.mem_flatMap]
  constructor
  · rintro ⟨a,h,e⟩
    obtain ⟨c,rfl⟩ := (name_iff i a).mp h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp e
    obtain ⟨l,k,hk,rfl⟩ := (modifier_iff _ _ _).mp hb
    exact ⟨⟨c,l⟩,k,hk,rfl⟩
  · rintro ⟨⟨c,l⟩,k,hk,rfl⟩
    exact ⟨_,(name_iff i _).mpr ⟨c,rfl⟩,List.mem_map.mpr
      ⟨_,(modifier_iff _ _ _).mpr ⟨l,k,hk,rfl⟩,rfl⟩⟩

def perform (i : Request) (p : Pair) : Result :=
  let a := p.1.vowels
  let b := p.2.vowels
  let units := if i.joined then [a ++ b] else [a,b]
  ⟨p.1.key,p.2.key,units.map (spoken i.school)⟩

def finalTrack : Form → List Surface
  | .kva => [.keep .svarita]
  | _ => [.keep .udatta,.keep .svarita]

/-- The independent output criterion uses only the lexical keys, the
reading of the pronoun, the school and whether the two words touch. -/
def expected (i : Request) (k : Form) : Result :=
  let ending := finalTrack k
  let lines := if i.joined then
    [Line.distinct (.keep .udatta :: middle i.school :: ending)]
  else
    [.distinct [.keep .udatta,.keep .svarita],.distinct ending]
  ⟨B007.patronymic i.founder .gotra,(secondWord k).key,lines⟩

private theorem terminal (s : School) (k : Form) :
    track s (secondWord k).vowels = finalTrack k := by
  cases k <;> cases s <;> rfl

private theorem touching (s : School) (k : Form) :
    track s (firstVowels ++ (secondWord k).vowels) =
      .keep .udatta :: middle s :: finalTrack k := by
  rw [← terminal s k]
  cases k <;> apply boundary <;> first | exact .inl rfl | exact .inr rfl

theorem transfer (i : Request) (k : Form) :
    perform i (tokens i k) = expected i k := by
  have closed : track i.school firstVowels = [.keep .udatta,.keep .svarita] := by
    cases i.school <;> rfl
  simp only [perform,tokens,firstWord,expected]
  split
  · exact congrArg (fun ts => Result.mk _ _ [.distinct ts]) (touching i.school k)
  · change Result.mk _ _ [.distinct (track i.school firstVowels),
      .distinct (track i.school (secondWord k).vowels)] = _
    rw [closed,terminal]

def utter : Pass Request Pair Result where
  accepts := Domain
  allows i p r := Domain i ∧ ∃ k, Available i.deixis k ∧ p = tokens i k ∧ r = expected i k
  run i := (pairs i).map fun p => (p,perform i p)
  checked := by
    intro i p r
    rw [List.mem_map]
    constructor
    · rintro ⟨a,h,e⟩
      obtain ⟨hd,k,hk,rfl⟩ := (pair_iff _ _).mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨hd,k,hk,rfl,transfer i k⟩
    · rintro ⟨hd,k,hk,rfl,rfl⟩
      exact ⟨_,(pair_iff _ _).mpr ⟨hd,k,hk,rfl⟩,by rw [transfer]⟩
  progress := by
    intro i
    exact ⟨fun h => ⟨_,_,h,regular i.deixis,.inl rfl,rfl,rfl⟩,
      fun ⟨_,_,h,_⟩ => h⟩

-- connects: Panini.Whole.TimeWord | Panini.Derivation.RecitedAccent | sound_complete | Both adverb derivations and the licensed name reach exactly the distinct contours, with separate domains at a break.
-- connects: Panini.Derivation.Patronymic | Panini.Derivation.RecitedAccent | sound_complete | The independent high recovered from a yañ name feeds a dependent fall or a lowered vowel before a real second word.
theorem sound_complete (i : Request) (r : Result) :
    r ∈ utter.outputs i ↔ Domain i ∧ ∃ k, Available i.deixis k ∧ r = expected i k := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨_,h,k,hk,_,e⟩
    exact ⟨h,k,hk,e⟩
  · rintro ⟨h,k,hk,e⟩
    exact ⟨_,h,k,hk,rfl,e⟩

theorem continues (i : Request) (p : Pair) (h : p ∈ pairs i) :
    (p,perform i p) ∈ utter.run i :=
  List.mem_map.mpr ⟨p,h,rfl⟩

theorem progress (i : Request) : (∃ r, r ∈ utter.outputs i) ↔ Domain i := by
  constructor
  · rintro ⟨r,h⟩
    exact ((sound_complete i r).mp h).1
  · intro h
    exact ⟨_,(sound_complete i _).mpr ⟨h,regular i.deixis,.inl rfl,rfl⟩⟩

/-- Even though kva begins with a fall, it blocks exactly as an
independent high does. A break neutralizes only the school contrast. -/
def secondPitch (r : Result) : Option Surface := do
  let .distinct ts ← r.lines.head? | none
  ts[1]?

theorem lowered_iff (i : Request) (r : Result) (h : r ∈ utter.outputs i) :
    secondPitch r = some .sannatara ↔ i.joined = true ∧ i.school = .common := by
  obtain ⟨_,k,_,rfl⟩ := (sound_complete i r).mp h
  cases a : i.joined <;> cases b : i.school <;>
    simp [secondPitch,expected,middle,a,b]

-- connects: Panini.Derivation.RecitedAccent | Panini.Whole.TimeWord | independent | A tral adverb contributes a second independent high. The t-marked at of kva contributes none even in a reading with adjacent falling contours.
theorem independent (i : Request) (p : Pair) (r : Result) (h : (p,r) ∈ utter.run i)
    (j : i.joined = true) :
    r.lines.map readPeaks =
      [some (if r.following = "kva" then [true,false,false] else [true,false,true,false])] := by
  obtain ⟨_,k,_,rfl,e⟩ := (utter.checked _ _ _).mp h
  rw [e,← transfer]
  simp only [perform,j,if_true,List.map_cons,List.map_nil,peaks_recovered]
  cases k <;> rfl

private theorem name_bound (i : Request) : (names i).length ≤ 1 := by
  rw [names,Patronymic.derive_eq]
  split
  · simp only [B071.address,B071.ordinary]
    repeat' split
    all_goals simp [List.filterMap_cons,family_result]
  · decide

private theorem adverb_bound (d : Deixis) (c : B084.Case) :
    (modifiers d c).length ≤ 2 := by
  apply Nat.le_trans (List.length_filterMap_le _ _)
  cases d <;> cases c <;> decide

theorem bound (i : Request) : (utter.outputs i).length ≤ 2 := by
  simp only [Pass.outputs,utter,List.length_map,pairs]
  have h := name_bound i
  cases e : names i with
  | nil => simp
  | cons a xs =>
    rw [e,List.length_cons] at h
    have x : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [x,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_map]
    exact adverb_bound _ _

def elder : Request :=
  {founder := .garga, family := {subject := ⟨70,true⟩,ancestors := [⟨40,true⟩,⟨10,false⟩]},
   deixis := .distal}

def question : Request := {elder with deixis := .question}

theorem cited :
    utter.outputs elder =
      [⟨"gārgya","tatra",[.distinct [.keep .udatta,.sannatara,.keep .udatta,.keep .svarita]]⟩] ∧
    ⟨"gārgya","kva",[.distinct [.keep .udatta,.sannatara,.keep .svarita]]⟩ ∈
      utter.outputs question ∧
    ⟨"vātsya","kva",[.distinct [.keep .udatta,.keep .svarita,.keep .svarita]]⟩ ∈
      utter.outputs {question with founder := .vatsa,school := .galava} := by
  decide +kernel

theorem prediction :
    ⟨"gārgya","kutra",[.distinct [.keep .udatta,.sannatara,.keep .udatta,.keep .svarita]]⟩ ∈
      utter.outputs question ∧
    (utter.outputs question).length = 2 := by decide +kernel

theorem controls :
    ⟨"gārgya","kva",[.distinct [.keep .udatta,.keep .svarita,.keep .svarita]]⟩ ∉
      utter.outputs question ∧
    ⟨"gārgya","kva",[.distinct [.keep .udatta,.keep .svarita],.distinct [.keep .svarita]]⟩ ∈
      utter.outputs {question with joined := false} ∧
    utter.outputs {question with cas := .abl} = [] ∧
    utter.outputs {elder with family.ancestors := [⟨40,true⟩,⟨10,false⟩,⟨0,false⟩]} = [] := by
  decide +kernel

end Panini.Whole.PitchWitness
