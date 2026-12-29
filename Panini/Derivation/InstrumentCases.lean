import Panini.Derivation.VoiceSense
import Panini.Grammar.Paradigm
import Panini.Batch.B015
import Panini.Batch.B110
import Panini.Batch.B170
import Panini.Batch.B192

/-!
# Instrumental and its competitors in ordinary speech

Take one separately mentioned dependent and its local construction.
The speaker supplies the intended relation and an ordinary short-a stem
of the right gender. A second procedure handles selected feminine āp
examples. We work with unexpressed relations, except where the departure
test explicitly varies this. Number is the ordinary count reading.
A response pairs a noun at pause with an optional independently cited
verb or directional form. Word order and external sandhi are outside
this fragment. A separate construction with hetu requires two agreeing
words. Negative conclusions are relative to the readings tested here.

Readings and examples follow the Kāśikā and Nyāsa
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.21.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.22.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.25.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.26.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.27.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.28.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.29.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.30.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.31.htm
-/

namespace Panini.Derivation.InstrumentCases

open Batch Grammar Integration
open Paradigm (Gender)
open B063 (Count)

inductive Row where
  | acc | ins | abl | gen
  deriving DecidableEq, Repr

def Row.case : Row → B063.Case
  | .acc => .acc | .ins => .instr | .abl => .abl | .gen => .gen

def selectRow : B025.Case → Option Row
  | .acc => some .acc | .ins => some .ins
  | .abl => some .abl | .gen => some .gen
  | _ => none

abbrev Choice := Row × Option String
abbrev Observation := String × Option String

def tag (cs : List B025.Case) (governor : Option String := none) : List Choice :=
  (cs.filterMap selectRow).map (·, governor)

/-- A cue of a particular class or state may have been taken up into
an already formed compound. Token identity distinguishes a different
occurrence of the same word. -/
def embedded (token : Nat) : Option B018.Compound → Bool
  | none => false
  | some c => token == c.first.token || token == c.second.token

inductive Cause where
  | ordinary | debt | quality
  deriving DecidableEq, Repr

def Cause.reading (feminine : Bool) : Cause → B025.Reason
  | .ordinary => .ordinary | .debt => .debt | .quality => .quality feminine

/-- An ordinary cause or the proposed instigator of a distinct original
agent. The latter is tested on the original graph before causation.
The instigator's role here has no other exponent. -/
inductive Force where
  | ordinary
  | instigator (s : B015.Scene) (mover original : Nat)

def agent : Force → Option Bool
  | .ordinary => some false
  | .instigator s m x =>
    if m ≠ x ∧ B015.baseAgent s x = some .kartr then some true else none

def causes (kind : Cause) (feminine : Bool) (f : Force) : List B025.Case :=
  (agent f).toList.flatMap (B025.bareReason (kind.reading feminine))

-- connects: Panini.Batch.B015 | Panini.Batch.B025 | technical_cause | Causal instrumental with the instigator analysis requires the original independent agent. A failed analysis gives no ordinary cause.
-- coverage: 1.4.55 | technical_cause | The mover's paired roles in the original control model yield the agentive branch in the unexpressed construction.
theorem technical_cause (s : B015.Scene) (m x : Nat) (v : B015.SimpleVerb)
    (kind : Cause) (feminine : Bool) :
    causes kind feminine (.instigator s m x) =
      if B015.causative s v m x m = [[.kartr,.hetu]] then [.ins] else [] := by
  by_cases h : m ≠ x ∧ B015.baseAgent s x = some .kartr
  · rw [if_pos ((B015.mover_both ..).2 (by simpa only [B015.independent_agent] using h))]
    simp only [causes, agent, if_pos h]
    rfl
  · rw [if_neg (mt (B015.mover_both ..).1 (by simpa only [B015.independent_agent] using h))]
    simp [causes, agent, h]

/-!
## Two ways of supplying an accompanying word

For sam + jñā and prati + jñā we take the finite non-recollective
object construction of VoiceSense, keeping the derivation of the middle.
The preverb sam before j gives the pause-independent internal spellings
saṃjānīte and sañjānīte. Both are retained for either object case.
-/

def preverb (sam : Bool) : List String :=
  if sam then
    let m := B192.nasals B192.ordinary [.sib .dental, .vowel .a]
      .labial (.stop .palatal .voiced) []
    if m = [.anusvara] then
      (B200.parasavarna .anusvara .j true).filterMap fun t =>
        match t with
        | .anusvara => some "saṃ" | .bare .«ñ» => some "sañ" | _ => none
    else []
  else ["prati"]

def knowing (sam : Bool) (x : Nat) : List Choice :=
  (VoiceSense.objectReadings sam x).flatMap fun (c, verb) =>
    (selectRow c).toList.flatMap fun r =>
      (preverb sam).map fun p => (r, some (p ++ verb))

-- connects: Panini.Derivation.VoiceSense | Panini.Batch.B200 | knowledge | Each eligible object row keeps both preverb contacts before the same middle verb.
theorem knowledge (sam : Bool) (x : Nat) :
    knowing sam x =
      if sam then [(.acc, some "saṃjānīte"), (.acc, some "sañjānīte"),
        (.ins, some "saṃjānīte"), (.ins, some "sañjānīte")]
      else [(.acc, some "pratijānīte")] := by
  cases sam <;> rfl

/-!
B110 supplies the directional derivative of uttara or dakṣiṇa before
the dependent's case is chosen. The input case belongs to that derivative's
source. Neither āti nor adhara has a case interface in this two-stem
fragment. We use the Kāśikā's split reading retaining genitive with enap.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.36.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.37.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.38.htm
-/

def key : B110.Axis → String
  | .uttara => "उत्तर" | .dakshina => "दक्षिण" | .adhara => "अधर"

def suffix : B110.Ending → Option B025.Ending
  | .aac => some .ac | .aahi => some .ahi
  | .atasuc => some .atasuc | .enap => some .enap | _ => none

def compass (a : B110.Axis) (c : B110.SourceCase) (d : B110.Distance) : List Choice :=
  (B110.directionals (.axis a) c .place d .ordinary).flatMap fun p =>
    (suffix p.suffix).toList.flatMap fun e =>
      tag (B025.dependentCases (.derived (key a) e)) (some p.word)

def enap : B110.Axis → String
  | .uttara => "uttareṇa" | .dakshina => "dakṣiṇena" | .adhara => "adhareṇa"

-- connects: Panini.Batch.B110 | Panini.Batch.B025 | compass_eq | Only available directional formations feed the lexical case rule for a separate dependent.
-- coverage: 2.3.29 | compass_eq | Āc and āhi take the ablative dependent after independent stem and distance checks.
-- coverage: 2.3.30 | compass_eq | The atasuc choice after uttara or dakṣiṇa takes the genitive.
-- coverage: 2.3.31 | compass_eq | Enap allows accusative and genitive together as alternatives only in the permitted near context.
-- coverage: 5.3.35 | compass_eq | Near enap in the place reading requires a nominative or locative source.
-- coverage: 5.3.36 | compass_eq | Southern āc survives both distance values with those source cases.
-- coverage: 5.3.37 | compass_eq | Southern āhi needs the far value and non-ablative source.
-- coverage: 5.3.38 | compass_eq | Northern āc and āhi share the far and non-ablative restrictions.
theorem compass_eq (a : B110.Axis) (c : B110.SourceCase) (d : B110.Distance) :
    compass a c d =
      if a = .adhara ∨ c = .other then [] else
        [(.gen, some (a.base ++ "ataḥ"))] ++
        (if c = .abl then [] else
          (if d = .near then [(.acc, some (enap a)), (.gen, some (enap a))] else []) ++
          (if a = .dakshina ∨ d = .far then [(.abl, some (a.base ++ "ā"))] else []) ++
          (if d = .far then [(.abl, some (a.base ++ "āhi"))] else [])) := by
  cases a <;> cases c <;> cases d <;> decide

inductive Query where
  | cue (token : Nat) (identifies : Bool) (attached : Option B018.Compound)
  | object (sam : Bool) (x : Nat)
  | cause (kind : Cause) (actor : Force)
  | start (first last place : Nat) (expressed : Bool)
  | location (a : B110.Axis) (c : B110.SourceCase) (d : B110.Distance)

def proposals : Query → List Choice
  | .cue i identifies attached => tag (B025.evidenceCases (.sign identifies (embedded i attached)))
  | .object p x => knowing p x
  | .cause kind f => tag (causes kind false f)
  | .start a b x m => tag (B025.placeCases (.depart a b) x m)
  | .location a c d => compass a c d

def realize (q : Query) (stem : String) (g : Gender) (k : Nat) : List Observation :=
  match Retroflex.base? stem, NumberCase.number? k with
  | some b, some n => (proposals q).flatMap fun (r, o) =>
      (Paradigm.forms b g r.case n).map (·, o)
  | _, _ => []

theorem realize_iff (q : Query) {stem b : String} (hb : Retroflex.base? stem = some b)
    (g : Gender) (k : Nat) (w : String) (o : Option String) :
    (w,o) ∈ realize q stem g k ↔ ∃ m s, NumberCase.number? k = some m ∧
      (s,o) ∈ proposals q ∧ w ∈ Paradigm.forms b g s.case m := by
  cases hn : NumberCase.number? k <;>
    simp [realize, hb, hn, List.mem_flatMap, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨s,_,hs,_,hw,rfl,rfl⟩
    exact ⟨s,hs,hw⟩
  · rintro ⟨s,hs,hw⟩
    exact ⟨s,o,hs,w,hw,rfl,rfl⟩

private theorem cells (g : Gender) (r s : Row) (n m : Count) :
    (s.case,m) ∈ Paradigm.readings g r.case n ↔ m = n ∧
      (s = r ∨ (n = .du ∧ ((r = .ins ∧ s = .abl) ∨ (r = .abl ∧ s = .ins)))) := by
  cases g <;> cases r <;> cases s <;> cases n <;> cases m <;> decide

/-- Across all constructions, knowing a possible reading of an observed
word fixes its number. Among these four cases only the dual instrumental
and ablative cannot always be distinguished this way. The accompanying
word must be compatible with the same proposal. -/
-- connects: Panini.Batch.B025 | Panini.Grammar.Paradigm | hearing | Recognition of a construction from an actual word, allowing only the dual merger among the four dependent cases.
theorem hearing (q : Query) {stem b w : String} (hb : Retroflex.base? stem = some b)
    (r : Row) {g : Gender} {n : Count} (hw : w ∈ Paradigm.forms b g r.case n)
    (k : Nat) (o : Option String) :
    (w,o) ∈ realize q stem g k ↔ NumberCase.number? k = some n ∧
      ((r,o) ∈ proposals q ∨ n = .du ∧
        ((r = .ins ∧ (.abl,o) ∈ proposals q) ∨ (r = .abl ∧ (.ins,o) ∈ proposals q))) := by
  rw [realize_iff q hb]
  simp only [← Paradigm.mem_search_iff, Paradigm.search_exact hw, cells]
  constructor
  · rintro ⟨m,s,h,hc,rfl,rfl | ⟨hn,⟨e,rfl⟩ | ⟨e,rfl⟩⟩⟩
    · exact ⟨h, Or.inl hc⟩
    · exact ⟨h, Or.inr ⟨hn,Or.inl ⟨e,hc⟩⟩⟩
    · exact ⟨h, Or.inr ⟨hn,Or.inr ⟨e,hc⟩⟩⟩
  · rintro ⟨h,hc | ⟨hn,⟨e,hc⟩ | ⟨e,hc⟩⟩⟩
    · exact ⟨_,_,h,hc,rfl,Or.inl rfl⟩
    · exact ⟨_,_,h,hc,rfl,Or.inr ⟨hn,Or.inl ⟨e,rfl⟩⟩⟩
    · exact ⟨_,_,h,hc,rfl,Or.inr ⟨hn,Or.inr ⟨e,rfl⟩⟩⟩

section
variable {stem b w v : String} (hb : Retroflex.base? stem = some b)
    {g : Gender} {k : Nat} {n : Count} (hk : NumberCase.number? k = some n)
    (hi : w ∈ Paradigm.forms b g .instr n) (ha : v ∈ Paradigm.forms b g .abl n)
include hb hk

-- connects: Panini.Batch.B018 | Panini.Batch.B025 | cue_iff | Either member of a supplied compound is unavailable as a separate sign.
-- coverage: 2.3.21 | cue_iff | An instrumental form as a class or state sign requires the identifying relation and a separate occurrence.
include hi in
theorem cue_iff (i : Nat) (identifies : Bool) (attached : Option B018.Compound) :
    (w,none) ∈ realize (.cue i identifies attached) stem g k ↔ identifies = true ∧
      (∀ c, attached = some c → i ≠ c.first.token ∧ i ≠ c.second.token) := by
  rw [hearing _ hb .ins hi]
  have separate : embedded i attached = false ↔
      ∀ c, attached = some c → i ≠ c.first.token ∧ i ≠ c.second.token := by
    cases attached <;> simp [embedded]
  rw [← separate]
  cases identifies <;> cases h : embedded i attached <;>
    simp [hk, proposals, tag, selectRow, B025.evidenceCases, h]

-- coverage: 2.3.22 | sam_iff | The optional instrumental of the finite non-recollective object is heard with either internal spelling of sam and excluded with prati.
include hi in
theorem sam_iff (sam : Bool) (x : Nat) (verb : String) :
    (w,some verb) ∈ realize (.object sam x) stem g k ↔ sam = true ∧
      (verb = "saṃjānīte" ∨ verb = "sañjānīte") := by
  rw [hearing _ hb .ins hi]
  cases sam <;> simp [hk, proposals, knowledge]

-- coverage: 2.3.23 | bare_iff | Ordinary causal instrument, retained for the instigator, with the dual form shared by the ablative.
-- coverage: 2.3.24 | bare_iff | Debt alone forces ablative in the non-agentive reading. Only the dual also looks instrumental there.
-- coverage: 2.3.25 | bare_iff | A nonfeminine quality without agency allows both cases, distinguished outside the dual.
include hi ha in
theorem bare_iff (kind : Cause) (f : Force) {a : Bool} (hf : agent f = some a) :
    ((w,none) ∈ realize (.cause kind f) stem g k ↔ a = true ∨ kind ≠ .debt ∨ n = .du) ∧
    ((v,none) ∈ realize (.cause kind f) stem g k ↔
        (a = false ∧ kind ≠ .ordinary) ∨ n = .du) := by
  rw [hearing _ hb .ins hi, hearing _ hb .abl ha]
  cases kind <;> cases a <;>
    simp [hk, proposals, causes, hf, Cause.reading, B025.bareReason, tag, selectRow]

-- coverage: 2.3.28 | departure_iff | An observed ablative form is available precisely at the unexpressed initial point of a genuine departure.
include ha in
theorem departure_iff (first last site : Nat) (m : Bool) :
    (v,none) ∈ realize (.start first last site m) stem g k ↔
      m = false ∧ first ≠ last ∧ site = first := by
  rw [hearing _ hb .abl ha]
  cases m <;> by_cases h : first ≠ last ∧ site = first <;>
    simp [hk, proposals, tag, B025.placeCases, selectRow, h]

end

/-!
## Singular pairs with the noun hetu

Read the literal hetu construction on the two cases of B025. The Kāśikā
also reports a broader usage with other cases or synonyms. Our rejection
statements concern only this narrow interpretation. For the first word
choose anna as an ordinary noun, or the principal masculine singular
readings of kim and yad. For these two slots only, ka and ya take the
same visible endings as ordinary short-a stems. The e/o contacts below
are internal, and the resulting genitive is put at pause.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.102.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.103.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.111.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.120.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.110.htm
-/

inductive Mention where
  | food | ask | relative
  deriving DecidableEq, Repr

def Mention.stem (c : B170.CaseName) : Mention → String
  | .food => "anna"
  | .ask => String.mk (B170.interrogative (.nominal ⟨c,.sg⟩))
  | .relative => String.mk (B170.tyadBase (.dental .yad) .principal true)

def mentionForms (m : Mention) (c : B025.Case) : List String :=
  if c = .ins ∨ c = .gen then
    let slot := if c = .ins then B170.CaseName.ins else .gen
    (Retroflex.base? (m.stem slot)).toList.flatMap fun b =>
      Paradigm.forms b (if m = .food then .neuter else .masc)
        (if c = .ins then .instr else .gen) .sg
  else []

def hetuForms : B025.Case → List String
  | .ins => (B176.decline (.short "het" .u .masc) .instr).map fun f =>
      f.base ++ f.last ++ f.aug ++ f.ending
  | .gen => (B176.decline (.short "het" .u .masc) (.ngit .gen)).flatMap fun f =>
      if f.last = "o" ∧ f.aug = "" ∧ f.ending = "as" then
        Paradigm.pause (String.mk (B128.oblique f.base.toList (.eng .o) .ngas))
      else []
  | _ => []

def named (head : String) (m : Mention) : List (String × String) :=
  (B025.namedReason head (m != .food)).flatMap fun (a,b) =>
    (mentionForms m a).flatMap fun left => (hetuForms b).map (left, ·)

-- connects: Panini.Batch.B025 | Panini.Batch.B170 | named_exact | Pronominal stems must be realized in the case authorized by the overt construction.
-- connects: Panini.Batch.B176 | Panini.Batch.B128 | named_exact | Guṇa in the genitive of hetu feeds the o contact with ṅas and pause.
-- coverage: 2.3.26 | named_exact | The ordinary noun anna with overt hetu gives a genitive pair.
-- coverage: 2.3.27 | named_exact | Masculine singular kim and yad in the restricted reading admit the two matching pairs only.
theorem named_exact (head : String) (m : Mention) :
    named head m = if head = "हेतु" then
        match m with
        | .food => [("annasya","hetoḥ")]
        | .ask => [("kasya","hetoḥ"),("kena","hetunā")]
        | .relative => [("yasya","hetoḥ"),("yena","hetunā")]
      else [] := by
  by_cases h : head = "हेतु"
  · subst head
    cases m <;> rfl
  · simp [named, B025.namedReason, h]

theorem instrumental_pair (head : String) (m : Mention) (w : String) :
    (w,"hetunā") ∈ named head m ↔ head = "हेतु" ∧
      ((m = .ask ∧ w = "kena") ∨ (m = .relative ∧ w = "yena")) := by
  rw [named_exact]
  cases m <;> by_cases h : head = "हेतु" <;> simp [h]

/-!
## Feminine instrumental singular

Use an ordinary āp stem supplied without final ā. We take the direct
gender restriction of 2.3.25, leaving broader causal alternatives from
other interpretations aside. In this feminine fragment only independent
signs and ordinary or quality causes have been implemented.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.105.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
-/

def apContact (f : B176.Form) : List String :=
  if f.last = "e" ∧ f.aug = "" ∧ f.ending = "ā" then
    (B126.junction true ⟨.internal, .nominal, none⟩ [] (.p .e) .aa []).filterMap fun path =>
      if path = [.p .a,.p .y,.aa] then some (f.base ++ ("ay" ++ f.ending)) else none
  else []

def feminineRows : Query → List Choice
  | .cue i id c => proposals (.cue i id c)
  | .cause .ordinary f => tag (causes .ordinary true f)
  | .cause .quality f => tag (causes .quality true f)
  | _ => []

def feminine (q : Query) (b : String) : List String :=
  (feminineRows q).flatMap fun (r,_) =>
    if r = .ins then (B176.decline (.ap b .ordinary) .instr).flatMap apContact else []

-- connects: Panini.Batch.B176 | Panini.Batch.B126 | feminine_quality | The feminine cause uses instrumental e with the following vowel and internal ay.
-- coverage: 2.3.25 | feminine_quality | Ordinary feminine quality causes in the āp singular have only the instrumental under the gender restriction.
theorem feminine_quality (b : String) (f : Force) :
    feminineRows (.cause .quality f) = (agent f).toList.map (fun _ => (.ins,none)) ∧
    feminine (.cause .quality f) b = (agent f).toList.map (fun _ => b ++ "ayā") := by
  unfold feminine
  simp only [feminineRows, causes]
  cases agent f with
  | none => exact ⟨rfl, rfl⟩
  | some a => cases a <;> exact ⟨rfl, rfl⟩

theorem feminine_cue (b : String) (i : Nat) (id : Bool) (c : Option B018.Compound) :
    feminine (.cue i id c) b =
      if id && !embedded i c then [b ++ "ayā"] else [] := by
  simp only [feminine, feminineRows, proposals, B025.evidenceCases]
  split <;> rfl

/-- An accusative noun disambiguates the direction reading. In particular
it cannot accompany the competing -taḥ form on this short list. -/
-- connects: Panini.Batch.B110 | Panini.Grammar.Paradigm | accusative_direction | Recognition of the near enap reading from a dependent's inflected form and the accompanying word.
theorem accusative_direction {stem b w : String} (hb : Retroflex.base? stem = some b)
    {g : Gender} {n : Count} (hw : w ∈ Paradigm.forms b g .acc n)
    {k : Nat} (hk : NumberCase.number? k = some n)
    (a : B110.Axis) (c : B110.SourceCase) (d : B110.Distance) (head : String) :
    (w,some head) ∈ realize (.location a c d) stem g k ↔ a ≠ .adhara ∧
      (c = .nom ∨ c = .loc) ∧ d = .near ∧ head = enap a := by
  rw [hearing _ hb .acc hw]
  cases a <;> cases c <;> cases d <;> simp [proposals, compass_eq, hk]

theorem embedded_occurrence (c : B018.Compound) (stem : String) (g : Gender) (k : Nat) :
    realize (.cue c.second.token true (some c)) stem g k = [] := by
  cases h : Retroflex.base? stem <;> cases t : NumberCase.number? k <;>
    simp [realize, h, t, proposals, B025.evidenceCases, embedded, tag]

example : realize (.cue 1 true none) "chātra" .masc 1 = [("chātreṇa",none)] ∧
    feminine (.cue 1 true none) "śikh" = ["śikhayā"] ∧
    feminine (.cue 1 false none) "śikh" = [] := by decide

example : realize (.object true 3) "chātra" .masc 1 =
    [("chātram",some "saṃjānīte"),("chātram",some "sañjānīte"),
     ("chātreṇa",some "saṃjānīte"),("chātreṇa",some "sañjānīte")] ∧
    realize (.object false 3) "chātra" .masc 1 =
    [("chātram",some "pratijānīte")] := by decide

example : realize (.cause .ordinary .ordinary) "dhana" .neuter 1 =
    [("dhanena",none)] ∧
    realize (.cause .quality .ordinary) "jāḍya" .neuter 1 =
    [("jāḍyena",none),("jāḍyāt",none),("jāḍyād",none)] ∧
    feminine (.cause .quality .ordinary) "prajñ" = ["prajñayā"] := by decide

example : realize (.cause .debt .ordinary) "śata" .neuter 1 =
    [("śatāt",none),("śatād",none)] ∧
    realize (.cause .debt (.instigator ⟨[1],[],[],[]⟩ 2 1)) "śata" .neuter 1 =
    [("śatena",none)] ∧
    realize (.cause .debt (.instigator ⟨[1,3],[(3,1)],[],[]⟩ 2 1)) "śata" .neuter 1 =
    [] := by decide

example : realize (.cause .quality .ordinary) "jāḍya" .neuter 2 =
    [("jāḍyābhyām",none),("jāḍyābhyām",none)] ∧
    realize (.cause .ordinary .ordinary) "anna" .neuter 1 = [("annena",none)] ∧
    ("annena","hetunā") ∉ named "हेतु" .food ∧
    ("kena","hetoḥ") ∉ named "हेतु" .ask := by decide

example : realize (.start 1 2 1 false) "grāma" .masc 1 =
    [("grāmāt",none),("grāmād",none)] ∧
    realize (.start 1 2 2 false) "grāma" .masc 1 = [] ∧
    realize (.start 1 2 1 true) "grāma" .masc 1 = [] := by decide

example : realize (.location .uttara .loc .near) "grāma" .masc 1 =
    [("grāmasya",some "uttarataḥ"),("grāmam",some "uttareṇa"),
     ("grāmasya",some "uttareṇa")] ∧
    realize (.location .dakshina .nom .far) "grāma" .masc 1 =
    [("grāmasya",some "dakṣiṇataḥ"),("grāmāt",some "dakṣiṇā"),
     ("grāmād",some "dakṣiṇā"),("grāmāt",some "dakṣiṇāhi"),
     ("grāmād",some "dakṣiṇāhi")] := by decide

example (q : Query) : realize q "hetu" .masc 1 = [] ∧ realize q "grāma" .masc 0 = [] :=
  ⟨rfl, rfl⟩

end Panini.Derivation.InstrumentCases
