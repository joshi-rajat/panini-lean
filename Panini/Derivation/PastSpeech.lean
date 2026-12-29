import Panini.Batch.B011
import Panini.Batch.B033
import Panini.Batch.B049
import Panini.Batch.B123
import Panini.Batch.B154
import Panini.Batch.B164
import Panini.Batch.B165
import Panini.Batch.B179
import Panini.Batch.B186
import Panini.Batch.B194
import Panini.Grammar.Paradigm
import Panini.Grammar.Visarga
import Panini.Grammar.VowelJunction
import Panini.Derivation.Tense
import Panini.Derivation.VerbalStem
import Panini.Derivation.ClassSigns
import Panini.Derivation.Reduplication

/-!
# Remembering a stay, reporting it, and answering a question

The Kāśikā uses vas 'dwell' both for remembered residence in 3.2.112–114
and for purā in 3.2.122. We realize the finite verb in isolation with
its actual person, number and ending. First plural is used for direct
recollection and forecasting, third plural for narration. A separate
reply example uses the first singular of kṛ. In all three constructions
the input is an analysed meaning and discourse, not an unparsed string.
No accent, preverb, emphatic denial, night-awake exception, or extra
speaker-specific alternatives are included.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.110.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.111.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.112.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.114.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.116.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.117.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.118.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.119.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.120.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.121.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.122.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.123.htm
-/

namespace Panini.Derivation.PastSpeech

open Batch Grammar

/-- One nonempty occurrence, including its start but excluding its finish.
Today begins at daybreak in this clock. It has already begun. -/
structure Scene where
  event : B045.Event
  daybreak : Nat
  now : Nat
  positive : event.start < event.finish
  begun : daybreak ≤ now

/-- B044's last tick is inclusive and its coordinates are relative to speech.
Do the subtraction on integers so that yesterday does not become zero. -/
def window (s : Scene) : B044.Window :=
  {first := (s.event.start : Int) - s.now
   last := (s.event.finish : Int) - 1 - s.now
   today := (s.daybreak : Int) - s.now
   ordered := by have := s.positive; omega
   begun := by have := s.begun; omega}

theorem time_bounds (s : Scene) :
    ((window s).last < (window s).today ↔ s.event.finish ≤ s.daybreak) ∧
    ((window s).last < 0 ↔ s.event.finish ≤ s.now) := by
  simp only [window]
  omega

def period (s : Scene) (indirect : Bool) := Tense.past (window s) indirect

-- coverage: 3.2.110 | time_cases | A completed stay containing any tick today retains general past, even if it began earlier.
-- coverage: 3.2.111 | time_cases | Finishing exactly at the day boundary counts as earlier. One tick later fails the test.
-- connects: Panini.Batch.B044 | Panini.Derivation.Tense | time_cases | Convert a half-open event to the prior inclusive time window before separating kinds of past knowledge.
theorem time_cases (s : Scene) (indirect : Bool) :
    period s indirect =
      if s.event.finish ≤ s.daybreak then
        some (if indirect then .indirectEarlier else .directEarlier)
      else if s.event.finish ≤ s.now then some .general else none := by
  simp only [period, Tense.past_exact, (time_bounds s).1, (time_bounds s).2]

/-! ## Finite vas

Following the Nyāsa on 112, 113 and 122, the two first-person thematic
forms differ at the stem and also in the survival of s in mas. In the
third plural laṅ and luṅ differ even in which ending replaces jhi.
We supply the absence of iṭ and the unprefixed bhvādi entry. The
ārdhadhātuka s of sic and the one of sya condition the same change of
final s. The first plural aorist is an extension of the same derivation
with secondary ma. In the perfect we use B194's short u representative
of the class including the merged ū.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.33.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.109.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.101.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.60.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.23.htm
-/

def augmented (body : String) (l : B154.Lakara := .lan) : String :=
  match body.toList with
  | [] => ""
  | h :: t => String.mk (B154.augment .ordinary false l h t).1

def thematic (stem : String) (e : B061.Ending) : String :=
  stem.dropRight 1 ++ VerbalStem.boundary ⟨"",e.text,e.pit⟩

def future : List String :=
  match B033.future (B033.root "vas") .lfT with
  | some (.add (.bare (.verb w)) .sya) =>
    let stem := String.mk (B179.joinAt (.ordinary w.toList) true "sya".toList)
    Paradigm.pause (thematic stem (B061.basic .parasmai .uttPl))
  | _ => []

def shaps : List String :=
  (B035.vikarana .bhvadi "vas" none .ordinary (.sarva .kartari)).map B035.Stage.join

def lived : List String :=
  shaps.map fun st => augmented (thematic st (B061.secondary false .uttPl))

def living : List String :=
  shaps.map fun st => thematic st (B061.basic .parasmai .praPl)

def imperfect : List String :=
  shaps.flatMap fun st =>
    match B063.substitute .others (.lang .interveningShap) B063.jhi with
    | .original _ =>
      match (B061.secondary false .praPl).text.toList with
      | ['a','n','t'] =>
        let rest := B186.padaLopa [.basic .n, .basic .t]
        let tail := String.join (rest.map (Visarga.iast ∘ B186.Phone.base))
        VowelJunction.surfaces (augmented (st.dropRight 1)) .internal false .a .a tail
      | _ => []
    | _ => []

inductive Subject where
  | we | they
  deriving Repr, DecidableEq

def Subject.slot : Subject → B063.Slot
  | .we => ⟨.parasmai,.first,.pl⟩
  | .they => B063.jhi

def sicEnding (p : Subject) : String :=
  match B063.substitute .others (.lung "vas" .audible) p.slot with
  | .jus => "us"
  | .original _ => (B061.secondary false .uttPl).text

def aorist (p : Subject) : List String :=
  if B034.initialReplacement (.plain [.v,.a,.s] false) = .sic then
    (B165.sic ⟨"v",'a',"s",.plain⟩ false).flatMap fun base =>
      let cs := B179.joinAt (.ordinary base.toList) true ('s' :: (sicEnding p).toList)
      Paradigm.pause (augmented (VerbalStem.spellEnding cs) .lun)
  else []

-- coverage: 3.1.33 | recalled_forms | Lṛṭ on vas inserts sya before the ordinary first plural mas.
-- coverage: 7.4.49 | recalled_forms | Final s becomes t before sya and before sic, but remains in the śap imperfect.
-- coverage: 7.3.101 | recalled_forms | Both recalled thematic bases lengthen a before the first plural m.
-- coverage: 3.4.99 | recalled_forms | Secondary ma versus primary mas distinguishes the two first-person thematic branches.
-- connects: Panini.Batch.B033 | Panini.Batch.B179 | recalled_forms | The s-initial exponent of the computed future sign produces vatsya.
-- connects: Panini.Batch.B061 | Panini.Derivation.VerbalStem | recalled_forms | Use first plural mas or its secondary residue in the thematic contact calculation.
theorem recalled_forms :
    future = ["vatsyāmaḥ"] ∧ lived = ["avasāma"] ∧ aorist .we = ["avātsma"] :=
  ⟨rfl,rfl,rfl⟩

-- coverage: 3.4.109 | plural_forms | Only audible sic feeds jus in this third plural contrast. Intervening śap blocks it.
-- coverage: 8.2.23 | plural_forms | The final nt of the third plural imperfect loses t at the pada edge.
-- connects: Panini.Batch.B063 | Panini.Batch.B165 | plural_forms | Audible sic causes both a stronger base and an alternative to the ordinary jhi path.
theorem plural_forms :
    aorist .they = ["avātsuḥ"] ∧ imperfect = ["avasan"] ∧ living = ["vasanti"] :=
  ⟨rfl,rfl,rfl⟩

/-! ## Recollection is not a date inference

A cue reports its sense separately from its spelling. The optional link
records the first occurrence from which another is recalled, and that
second occurrence. Mere juxtaposition, reference to some other stay, and
self-reference do not constitute the supplied relation. This is an
encoding of the lakṣaṇa–lakṣya relation, not a time-gap test.
-/

structure Cueing where
  source : Nat
  target : Nat
  deriving Repr, DecidableEq

structure Recall where
  cue : B045.Cue
  yad : Bool
  stay : Nat
  cueing : Option Cueing := none
  deriving Repr, DecidableEq

def linked (r : Recall) : Bool :=
  r.cueing.any fun e => e.source == r.stay && e.target != r.stay

def continuation (r : Recall) : B045.Continuation :=
  if linked r then .cuesFurtherEvent else .single

theorem link_iff (r : Recall) :
    linked r = true ↔ ∃ target, target ≠ r.stay ∧ r.cueing = some ⟨r.stay,target⟩ := by
  cases h : r.cueing with
  | none => simp [linked,h]
  | some e =>
    rcases e with ⟨s,t⟩
    by_cases he : s = r.stay <;> simp [linked,h,he]

def memory (s : Scene) (r : Recall) : List B045.Lakara :=
  (period s false).toList.flatMap fun p =>
    B045.recollection (p = .directEarlier) r.cue r.yad (continuation r)

def we : B045.Lakara → List String
  | .lrt => future
  | .lang => lived
  | .lung => aorist .we
  | _ => []

def remember (s : Scene) (r : Recall) : List String :=
  (memory s r).flatMap we

theorem memory_eq (s : Scene) (r : Recall) :
    memory s r =
      if s.event.finish ≤ s.daybreak then
        if r.cue.reminds then
          if linked r then [.lrt,.lang] else if r.yad then [.lang] else [.lrt]
        else [.lang]
      else if s.event.finish ≤ s.now then [.lung] else [] := by
  rw [memory, time_cases]
  split
  · cases h : r.cue.reminds <;> cases hl : linked r <;>
      simp [B045.recollection,continuation,hl,h,B045.Past.ordinary]
  · split <;> rfl

-- coverage: 3.2.112 | remember_eq | An earlier stay directly recalled without yad or a linked event gives vatsyāmaḥ. A non-memory use of budhyase does not.
-- coverage: 3.2.113 | remember_eq | Overt complementizer yad restores avasāma for a simple earlier recollection.
-- connects: Panini.Derivation.Tense | Panini.Batch.B045 | remember_eq | Classify the interval before applying the memory selector, retaining lṛṭ as an actual outcome.
-- connects: Panini.Batch.B045 | Panini.Derivation.VerbalStem | remember_eq | The remembered stay is realized with first plural contact for either thematic reading.
theorem remember_eq (s : Scene) (r : Recall) :
    remember s r =
      if s.event.finish ≤ s.daybreak then
        if r.cue.reminds then
          if linked r then ["vatsyāmaḥ","avasāma"]
          else if r.yad then ["avasāma"] else ["vatsyāmaḥ"]
        else ["avasāma"]
      else if s.event.finish ≤ s.now then ["avātsma"] else [] := by
  rw [remember,memory_eq]
  repeat' first | rfl | split

theorem remember_iff (s : Scene) (r : Recall) (w : String) :
    w ∈ remember s r ↔
      (w = "vatsyāmaḥ" ∧ s.event.finish ≤ s.daybreak ∧ r.cue.reminds ∧
        (r.yad = false ∨ linked r)) ∨
      (w = "avasāma" ∧ s.event.finish ≤ s.daybreak ∧
        (r.cue.reminds = false ∨ r.yad ∨ linked r)) ∨
      (w = "avātsma" ∧ s.daybreak < s.event.finish ∧ s.event.finish ≤ s.now) := by
  rw [remember_eq]
  repeat' split
  all_goals simp_all [← Nat.not_le]

theorem yad_matters (s : Scene) (r : Recall) :
    remember s {r with yad := true} ≠ remember s {r with yad := false} ↔
      s.event.finish ≤ s.daybreak ∧ r.cue.reminds ∧ linked r = false := by
  rw [remember_eq,remember_eq]
  simp only [linked, if_true, Bool.false_eq_true, if_false]
  repeat' split
  all_goals simp_all [← Nat.not_le]

/-- Independent forecast of the start of a stay, retaining only the
simple future in this contrast. Other days can license luṭ instead.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.13.htm -/
def forecast (s : Scene) (remaining : Nat) : List String :=
  (B049.finite {first := s.event.start - s.now} remaining .plain).flatMap fun
    | .lrt => we .lrt
    | _ => []

-- coverage: 3.3.13 | future_iff | Only a strictly future start within the remaining ticks today yields the simple future in this plain forecast.
-- connects: Panini.Batch.B049 | Panini.Batch.B033 | future_iff | The ordinary lṛṭ selection and the past-memory lṛṭ share one sya construction.
theorem future_iff (s : Scene) (remaining : Nat) :
    forecast s remaining =
      if s.now < s.event.start ∧ s.event.start ≤ s.now + remaining
      then ["vatsyāmaḥ"] else [] := by
  simp only [forecast,B049.finite,B049.regular,B049.beyond,B049.delays,List.all_cons,
    List.all_nil,Bool.and_true,decide_eq_true_eq]
  repeat' first | rfl | omega | split

theorem disjoint_windows (s : Scene) (r : Recall) (remaining : Nat) :
    remember s r = [] ∨ forecast s remaining = [] := by
  rw [future_iff]
  have := s.positive
  have := s.begun
  split
  · left
    rw [remember_eq, if_neg (by omega), if_neg (by omega)]
  · exact Or.inr rfl

/-! ## Linked recollection of dining

Here the second event is explicitly supplied as eating during the
remembered stay. The output is the pair of predicates, omitting objects
and other surrounding words. We reconstruct just the *parallel* readings
illustrated in the Kāśikā on 3.2.114. This synchronized query makes no
claim that a mixed pair is impossible more generally.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.111.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.40.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.30.htm
-/

def eatPast : List String :=
  let ending := B061.middle .lang .uttPl
  let weak : B156.Ending := ⟨'m', ending.text.drop 1, if ending.pit then .plain else .ngit, true⟩
  (B035.vikarana .rudhadi "bhuj" none .ordinary (.sarva .kartari)).flatMap fun st =>
    (ClassSigns.build {stage := st}).flatMap fun b =>
      (B156.stems b weak false).filterMap fun form =>
        match form.toList with
        | ['B','u','n','j'] =>
          let pair := B199.contact .internal .dental (.stop .nasal) .palatal (.stop .third)
          some (augmented ("bhu" ++ Visarga.iast pair.1 ++ Visarga.iast pair.2 ++ ending.text))
        | _ => none

def eatFuture : List String :=
  match B033.future (B033.root "Buj") .lfT with
  | some (.add (.bare (.verb w)) .sya) =>
    let before := B175.regular w.toList .simple {kind := .ardha, first := 's', rest := ['y','a']}
    let ending := B061.basic .atmane .uttPl
    let mahe := {ending with text := String.mk (B061.replaceTi ending.text.toList)}
    match before.reverse with
    | last :: rev =>
      (B187.forms (B187.verb w) ⟨rev.reverse,last,"sya".toList⟩).filterMap fun
        | ['B','o','g','s','y','a'] =>
          let sib := (B194.internal .affix [.sound .g] [.sound .y]).pick false
          let stop := B200.before .velar true false sib
          some (thematic ("bho" ++ Visarga.iast stop ++ Visarga.iast sib ++ "ya") mahe)
        | _ => none
    | _ => []
  | _ => []

def dining (sense : B011.Sense) (l : B045.Lakara) : List String :=
  let ok := fun k => B011.choose .bhujRudh {sense} (.finite k) = .atmane
  match l with
  | .lang => if ok .lang then eatPast else []
  | .lrt => if ok .lrt then eatFuture else []
  | _ => []

-- coverage: 1.3.66 | meal_forms | The consumption reading of rudhādi bhuj permits both middle paths. Protection excludes these middle realizations.
-- coverage: 3.1.78 | meal_forms | Rudhādi bhuj takes the infixed śnam in the imperfect predicate of the paired recollection.
-- coverage: 6.4.111 | meal_forms | The weak first plural middle loses the a of infixed na, exposing n before j.
-- coverage: 8.4.40 | meal_forms | The exposed n becomes ñ before j in abhuñjmahi.
-- connects: Panini.Batch.B011 | Panini.Batch.B061 | meal_forms | Check entitlement to the middle before distinguishing the two endings.
-- connects: Panini.Derivation.ClassSigns | Panini.Batch.B199 | meal_forms | The weakened infix supplies the dental that undergoes palatal assimilation.
theorem meal_forms :
    dining .consumption .lrt = ["bhokṣyāmahe"] ∧ dining .consumption .lang = ["abhuñjmahi"] ∧
    dining .protection .lrt = [] ∧ dining .protection .lang = [] := ⟨rfl,rfl,rfl,rfl⟩

def pair (s : Scene) (r : Recall) : List (String × String) :=
  if r.cue.reminds && linked r then
    (memory s r).flatMap fun l =>
      (we l).flatMap fun residence => (dining .consumption l).map (residence, ·)
  else []

-- coverage: 3.2.114 | pair_eq | With or without yad, both cited parallel pairs arise for a direct earlier memory with a genuine second-event link.
-- connects: Panini.Batch.B045 | Panini.Batch.B011 | pair_eq | A single memory choice feeds two differently voiced first plural predicates.
theorem pair_eq (s : Scene) (r : Recall) :
    pair s r =
      if s.event.finish ≤ s.daybreak ∧ r.cue.reminds ∧ linked r then
        [("vatsyāmaḥ","bhokṣyāmahe"),("avasāma","abhuñjmahi")]
      else [] := by
  rw [pair,memory_eq]
  cases r.cue.reminds <;> cases linked r <;>
    simp only [Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, and_false,
      and_true, if_false, if_true]
  all_goals repeat' first | rfl | split

theorem pair_recovery (s : Scene) (r : Recall) :
    (pair s r).length = 2 ↔
      s.event.finish ≤ s.daybreak ∧ r.cue.reminds ∧
        ∃ target, target ≠ r.stay ∧ r.cueing = some ⟨r.stay,target⟩ := by
  rw [← link_iff,pair_eq]
  split <;> simp_all [← Nat.not_le]

/-! ## Third plural narration and present ambiguity

The ordinary present branch describes an ongoing stay without a narrative
particle. Dates of a past statement come from the same Scene. We use
B045's analysis of recent as a qualification of the event asked about,
separate from the question itself. No numerical threshold is invented.
-/

def perfect : List String :=
  let us := B061.perfectActive .praPl
  let kit := B005.lit ⟨[.v],.a,[.s]⟩ us.pit == .kit
  let copies := B123.perfect kit B123.vas
  let ab := B179.reduceCopy .other false (Reduplication.inputCopy copies.first)
  match ab.onset, ab.v, ab.coda, copies.second with
  | [], .u, [], ⟨[],.u,[.s]⟩ =>
    let sib := (B194.internal .vas [.sound .u] [.sound .u,.sound .s]).pick false
    (VowelJunction.surfaces "" .internal false .u .u
      (Visarga.iast sib ++ us.text)).flatMap Paradigm.pause
  | _,_,_,_ => []

-- coverage: 6.1.15 | perfect_form | The non-pit us licenses the kit path, vocalizing v of vas before the perfect copy.
-- coverage: 8.3.60 | perfect_form | The s of vas following the merged high vowel is retroflex in ūṣuḥ.
-- connects: Panini.Batch.B005 | Panini.Batch.B123 | perfect_form | The actual perfect ending determines whether the base has been vocalized before doubling.
-- connects: Panini.Batch.B123 | Panini.Batch.B194 | perfect_form | The resulting u-class vowel gives the necessary trigger for ṣ.
theorem perfect_form :
    perfect = ["ūṣuḥ"] ∧ (B123.perfect false B123.vas).second = B123.vas := ⟨rfl,rfl⟩

def they : Tense.Selection → List String
  | .lat => living | .lang => imperfect
  | .lit => perfect | .lung => aorist .they
  | _ => []

def narrate (s : Scene) (i : Bool) (style : B045.Narrative) : List String :=
  (Tense.select (.story (window s) i style)).flatMap they

def oldForms (i : Bool) (style : B045.Narrative) : List String :=
  if Tense.hasSma style then ["vasanti"]
  else if style = .temporal true false then ["avātsuḥ","vasanti",if i then "ūṣuḥ" else "avasan"]
  else if i then if Tense.pairsPast style then ["avasan","ūṣuḥ"] else ["ūṣuḥ"]
  else ["avasan"]

theorem earlier_exact (i : Bool) (style : B045.Narrative) :
    (Tense.earlier i style).flatMap they = oldForms i style := by
  cases style with
  | plain q r | temporal q r => cases i <;> cases q <;> cases r <;> rfl
  | marked _ => cases i <;> rfl

-- coverage: 3.2.122 | narrative_eq | Earlier purā without sma preserves the appropriate ordinary third plural beside avātsuḥ and vasanti.
-- connects: Panini.Derivation.Tense | Panini.Batch.B063 | narrative_eq | Past choices of one vas event reach the plural jhi or jus branch without splitting the event into different time readings.
theorem narrative_eq (s : Scene) (i : Bool) (style : B045.Narrative) :
    narrate s i style =
      if s.event.finish ≤ s.daybreak then oldForms i style
      else if s.event.finish ≤ s.now then ["avātsuḥ"] else [] := by
  rw [narrate,Tense.story_eq]
  simp only [(time_bounds s).1,(time_bounds s).2]
  split
  · exact earlier_exact i style
  · split <;> rfl

-- coverage: 3.2.115 | perfect_recovery | The perfect ūṣuḥ recovers indirect knowledge of an earlier stay and the absence of sma.
-- connects: Panini.Derivation.Tense | Panini.Batch.B123 | perfect_recovery | The indirect reading is recovered from a complete reduplicated surface word.
theorem perfect_recovery (s : Scene) (i : Bool) (style : B045.Narrative) :
    "ūṣuḥ" ∈ narrate s i style ↔
      s.event.finish ≤ s.daybreak ∧ i ∧ Tense.hasSma style = false := by
  rw [narrative_eq]
  split
  · rename_i old
    rw [and_iff_right old]
    cases style with
    | plain q r | temporal q r => cases i <;> cases q <;> cases r <;> decide
    | marked w => cases i <;> cases w <;> decide
  · rename_i h
    rw [iff_false_intro h,false_and,iff_false]
    split <;> decide

-- coverage: 3.2.116 | two_forms | Both ha and śaśvat allow exactly avasan and ūṣuḥ together for an indirect earlier report.
-- coverage: 3.2.117 | two_forms | In unmarked narration only a question about a recent event can give that pair.
theorem two_forms (s : Scene) (i : Bool) (style : B045.Narrative) :
    narrate s i style = ["avasan","ūṣuḥ"] ↔
      s.event.finish ≤ s.daybreak ∧ i ∧ Tense.pairsPast style := by
  rw [narrative_eq]
  split
  · rename_i old
    rw [and_iff_right old]
    cases style with
    | plain q r | temporal q r => cases i <;> cases q <;> cases r <;> decide
    | marked w => cases i <;> cases w <;> decide
  · rename_i h
    rw [iff_false_intro h,false_and,iff_false]
    split <;> decide

def current (s : Scene) : List String :=
  (B045.ordinaryPresent s.event s.now).toList.flatMap fun
    | .lat => they .lat
    | _ => []

-- coverage: 3.2.123 | current_exact | Vasanti in an ordinary ongoing statement lasts from the start through the tick before completion.
theorem current_exact (s : Scene) :
    current s = if s.event.start ≤ s.now ∧ s.now < s.event.finish then ["vasanti"] else [] := by
  simp only [current,B045.ordinaryPresent,B045.Event.ongoing,decide_eq_true_eq]
  split <;> rfl

-- coverage: 3.2.118 | shared_present | Sma in earlier indirect narration always gives vasanti instead of ūṣuḥ, even with purā.
-- coverage: 3.2.119 | shared_present | The same surface form also replaces avasan in direct earlier narration.
-- connects: Panini.Batch.B045 | Panini.Derivation.Tense | shared_present | The past and present readings of the same word are disjoint on the time axis.
theorem shared_present (s : Scene) (i pura : Bool) :
    (narrate s i (.temporal pura true) = ["vasanti"] ↔ s.event.finish ≤ s.daybreak) ∧
    ("vasanti" ∈ narrate s i (.temporal pura true) → current s = []) := by
  rw [narrative_eq,current_exact]
  have := s.begun
  split
  · rename_i old
    rw [if_neg (show ¬(s.event.start ≤ s.now ∧ s.now < s.event.finish) by omega)]
    exact ⟨⟨fun _ => old,fun _ => rfl⟩,fun _ => rfl⟩
  · rename_i h
    rw [iff_false_intro h]
    split <;> simp

/-! ## Answers

The question and reply are separately analysed. The index tells which
question, if any, is addressed. The topic identifies the action asked
about. For instance the cited *akārṣīḥ kaṭaṃ devadatta* asks whether
the addressee made a mat. A question about some other action will not
license the present here. We print the finite word in isolation.

In accord with B045 we take the general past interpretation of the
Kāśikā on 120. For this test only, restrict the past action to one
that just ended, with its last tick today. The question immediately
precedes the utterance. The aorist here is non-Vedic active without iṭ.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.59.htm
-/

def make : Tense.Selection → List String
  | .lat =>
    let mi := B061.basic .parasmai .uttSg
    let e : B156.Ending := ⟨mi.text.toList.headD ' ', String.mk mi.text.toList.tail,
      if mi.pit then .plain else .ngit, true⟩
    let aff : B175.Affix :=
      {kind := .sarvaTin, first := e.initial, rest := e.rest.toList, pit := mi.pit}
    (ClassSigns.Entry.ordinary .kr).flatMap fun st =>
      (ClassSigns.build {stage := st}).flatMap fun b =>
        (B156.stems b e false).map fun stem =>
          String.mk (B175.regular stem.toList .simple aff) ++ B156.suffix b e false
  | .lung =>
    if B034.initialReplacement .kr = .sic then
      let strengthened := B164.sicStep "kf".toList .sic .parasmai
      let am := (B061.secondary false .uttSg).text
      match strengthened.getLast?, am.toList.head? with
      | some 'r', some 'a' =>
        let sib := (B194.internal .affix [.sound .r] [.sound .a]).pick false
        [augmented (VerbalStem.spellEnding strengthened ++ Visarga.iast sib ++ am) .lun]
      | _, _ => []
    else []
  | _ => []

-- coverage: 7.2.1 | make_forms | Active sic strengthens final ṛ to ār before the first singular am.
-- coverage: 8.3.59 | make_forms | The new r triggers ṣ in the affix before am.
-- connects: Panini.Batch.B164 | Panini.Batch.B194 | make_forms | Vṛddhi supplies the actual left context for retroflexion of sic.
theorem make_forms : make .lat = ["karomi"] ∧ make .lung = ["akārṣam"] := ⟨rfl,rfl⟩

structure Prompt where
  index : Nat
  topic : Nat
  deriving Repr, DecidableEq

structure Turn where
  preceding : Option Prompt
  respondsTo : Option Nat
  topic : Nat
  word : B045.Particle
  deriving Repr, DecidableEq

def answers (t : Turn) : Bool :=
  t.preceding.any fun q => t.respondsTo == some q.index && t.topic == q.topic

theorem answers_iff (t : Turn) :
    answers t = true ↔ ∃ q, t.preceding = some q ∧
      t.respondsTo = some q.index ∧ t.topic = q.topic := by
  cases h : t.preceding <;> simp [answers,h]

def immediate (s : Scene) : Bool :=
  decide (s.event.finish = s.now ∧ s.daybreak < s.event.finish)

def reply (s : Scene) (t : Turn) : List String :=
  if immediate s then
    (Tense.select (.reply t.preceding.isSome (answers t) t.word)).flatMap make
  else []

-- coverage: 3.2.120 | reply_eq | In an actual reply nanu forces karomi. A mismatch of topic or question restores the ordinary past.
-- coverage: 3.2.121 | reply_eq | In the same reply na and nu preserve the aorist akārṣam beside karomi.
-- connects: Panini.Derivation.Tense | Panini.Derivation.ClassSigns | reply_eq | A first singular kṛ reply uses the strong u stem exactly on the licensed present path.
theorem reply_eq (s : Scene) (t : Turn) :
    reply s t =
      if immediate s then
        if answers t then
          match t.word with
          | .nanu => ["karomi"]
          | .na | .nu => ["karomi","akārṣam"]
          | .absent => ["akārṣam"]
        else ["akārṣam"]
      else [] := by
  unfold reply
  split
  · cases hp : t.preceding with
    | none => simp only [answers,hp]; cases t.word <;> rfl
    | some q => cases answers t <;> cases t.word <;> rfl
  · rfl

theorem reply_recovery (s : Scene) (t : Turn) :
    "karomi" ∈ reply s t ↔ immediate s ∧ t.word ≠ .absent ∧
      ∃ q, t.preceding = some q ∧ t.respondsTo = some q.index ∧ t.topic = q.topic := by
  rw [reply_eq,← answers_iff]
  cases immediate s <;> cases answers t <;> cases t.word <;> decide

theorem reply_pair_iff (s : Scene) (t : Turn) :
    reply s t = ["karomi","akārṣam"] ↔
      immediate s ∧ answers t ∧ (t.word = .na ∨ t.word = .nu) := by
  rw [reply_eq]
  cases immediate s <;> cases answers t <;> cases t.word <;> decide

theorem dialogue_tests :
    let s : Scene := ⟨⟨12,15⟩,10,15,by decide,by decide⟩
    let t : Turn := ⟨some ⟨4,7⟩,some 4,7,.nanu⟩
    reply s t = ["karomi"] ∧
    reply s {t with word := .nu} = ["karomi","akārṣam"] ∧
    reply s {t with topic := 8} = ["akārṣam"] ∧
    reply s {t with respondsTo := some 3} = ["akārṣam"] ∧
    reply s {t with preceding := none} = ["akārṣam"] ∧
    reply {s with now := 16, begun := by decide} t = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem memory_tests :
    let s : Scene := ⟨⟨7,10⟩,10,15,by decide,by decide⟩
    let r : Recall := ⟨.smarasi,true,4,some ⟨4,6⟩⟩
    pair s r = [("vatsyāmaḥ","bhokṣyāmahe"),("avasāma","abhuñjmahi")] ∧
    pair s {r with cueing := some ⟨4,4⟩} = [] ∧
    remember s {r with cueing := some ⟨3,6⟩} = ["avasāma"] ∧
    remember s {r with yad := false, cueing := none} = ["vatsyāmaḥ"] ∧
    remember {s with event := ⟨7,11⟩, positive := by decide} r = ["avātsma"] ∧
    narrate s true (.temporal true false) = ["avātsuḥ","vasanti","ūṣuḥ"] ∧
    current s = [] ∧
    forecast {s with event := ⟨16,22⟩, positive := by decide} 2 = ["vatsyāmaḥ"] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Derivation.PastSpeech
