import Panini.Whole.AoristWitness
import Panini.Whole.YuVuStem
import Panini.Whole.PassiveWitness
import Panini.Certified.ClassMarkers
import Panini.Certified.ItMarkers
import Panini.Certified.StemElisions
import Panini.Certified.VedicAlternation

/-!
# The reaped field in two histories of luṅ ta

The second pair in the Kāśikā on 3.1.62 is *alāvi kedāraḥ svayam eva*,
*alaviṣṭa kedāraḥ svayam eva*. The gloss prāptavibhāṣā and the last
counterexample distinguish the ordinary passive. Only the self pair is
quoted for this lexical item. The passive of lū below is a prediction.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.62.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.66.htm

Follow the Kāśikā on 3.1.87 and its Nyāsa on the same bearer, root and
process. The agent keeps its own relation when the verbal operations
transfer. The description of the verbal middle uses 1.3.13 as in ItMarkers.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.87.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.13.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.46.htm

The cli site, competing sic, grade and exposure of i follow the Kāśikā.
The third example at 6.4.104 is alāvi. For the final consonants and aṭ
see the sources in AoristWitness. We reuse its results for arbitrary
left contexts. Its five agentive roots leave this vowel-final example open.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.43.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.44.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.115.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.104.htm

Scope is bare kryādi lūñ in cutting, regular seṭ before middle sic,
ordinary augmented luṅ, third singular masculine kedāra as the one overt
controller, either the sole agent or the object of a distinct implicit
cutter. The event, lexical analysis, intended controller and comparison
readings are given. Co-reference denotes spontaneous activity here,
excluding reflexive transitive events. A different bearer, root, process
or prior relation cannot supply the comparison. No independent agent
construction, adjunct generation, other number, Vedic option, accent or
external sandhi. The outputs are pairs of isolated IAST words.

AoristOverrides treats kṛ, bhid and duh under a simpler comparison.
Only the general expression-to-case lemma of PassiveWitness is used.
Neither obstruction nor any cow or external agent inflection occurs here.
-/

namespace Panini.Whole.ActObject

open Batch Certified Grammar Derivation
open B126 (Phone)
open CaseAssignment (Slot)
open B063 (Case)

structure Input where
  event : Nat
  land : Nat
  cutter : Nat
  bearer : Nat
  comparisons : List (String × ClassMarkers.Reading)
  count : Nat := 1
  current : Option PastStems.Marker := none

def Earlier (x : Input) :=
  ("lūñ",ClassMarkers.Reading.mk x.land .object "reaping" x.bearer) ∈ x.comparisons

def Domain (x : Input) :=
  x.current = none ∧ x.count = 1 ∧ x.land = x.bearer ∧
    (x.cutter = x.land → Earlier x)

instance (x : Input) : Decidable (Domain x) := by
  unfold Domain Earlier
  infer_instance

def comparison (x : Input) : ClassMarkers.Predication :=
  ⟨⟨x.land,.agent,"reaping",x.bearer⟩,true,x.comparisons,[]⟩

def host : ClassMarkers.Host := ⟨YuVuStem.key .lu,[]⟩

def gains (x : Input) (e : ClassMarkers.Effect) :=
  ClassMarkers.run ClassMarkers.objectLike
    ⟨host,comparison x,host,⟨x.land,.agent,e⟩⟩

/-- The two privileges are tested on the very same predication and the
retained relation is checked in each proposed transfer. -/
theorem gains_iff (x : Input) (e : ClassMarkers.Effect) (h : e = .middle ∨ e = .cin) :
    gains x e = true ↔ x.land = x.bearer ∧ Earlier x := by
  rw [gains,ClassMarkers.exactObjectLike.iff_spec]
  rcases h with rfl | rfl <;>
    simp [ClassMarkers.ObjectLike,ClassMarkers.same,
      ClassMarkers.TransferOf,ClassMarkers.answer,comparison,Earlier,host,YuVuStem.key] <;>
    exact (ClassMarkers.compare_iff host (comparison x)).symm

inductive Mode where
  | acting | patient
  deriving DecidableEq

def mode (x : Input) : Mode := if x.cutter = x.land then .acting else .patient

def middle (m : Mode) : ItMarkers.RoleSelection :=
  ⟨if m = .acting then .karmakartari else .karman,
    ⟨.finite ⟨.prathama,.singular⟩,.tang .ta⟩⟩

def eligible (x : Input) :=
  Personal.number x.count == some .eka &&
    (if mode x = .acting then gains x .middle && gains x .cin
     else x.land == x.bearer) && ItMarkers.nonAgent (middle (mode x))

theorem eligible_iff (x : Input) : eligible x = true ↔
    x.count = 1 ∧ x.land = x.bearer ∧ (x.cutter = x.land → Earlier x) := by
  have mid (m : Mode) : ItMarkers.nonAgent (middle m) = true := by
    apply (ItMarkers.exactNonAgent.iff_spec _).mpr
    refine ⟨?_,.inr ⟨.ta,rfl,rfl⟩⟩
    cases m
    · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)
  have one : Personal.number x.count = some .eka ↔ x.count = 1 :=
    StudyStem.number_iff _ _
  simp only [eligible,Bool.and_eq_true,mid,and_true,beq_iff_eq,one]
  by_cases h : x.cutter = x.land <;>
    simp [mode,h,gains_iff x .middle (.inl rfl),gains_iff x .cin (.inr rfl)]

def empty (x : Input) : PastStems.Input :=
  {root := .lex host.root, form := .vocalized [.c "l"] .longU [], gana := .kri,
   current := x.current, next := .lung .middle .third .sg,
   meaning := if mode x = .acting then .objectAgent else .object}

def entered (x : Input) : PastStems.Input :=
  let w := (PastStems.trial (empty x) .cli).out
  {empty x with current := some w.slot, next := w.next}

def withdrawn (x : Input) : PastStems.Input :=
  let w := (PastStems.denial (entered x) .cin).out
  {entered x with current := some w.slot, next := w.next}

def grant (x : Input) :=
  eligible x && PastStems.run PastStems.cli (PastStems.trial (empty x) .cli) &&
    PastStems.run PastStems.cin (PastStems.trial (entered x) .cin)

def fallback (x : Input) :=
  PastStems.run PastStems.selfVowel (PastStems.denial (entered x) .cin) &&
    PastStems.run PastStems.sic (PastStems.trial (withdrawn x) .sic)

private theorem gives (x : PastStems.Input) (m : PastStems.Marker) :
    PastStems.Gives (PastStems.trial x m) m :=
  (PastStems.shape_iff _ _ _ _ none).mp rfl

-- connects: Panini.Certified.ClassMarkers | Panini.Certified.PastStems | grant_iff | Matching the earlier object licenses access to the middle and ciṇ without changing the agent into an object.
-- connects: Panini.Certified.ItMarkers | Panini.Certified.PastStems | grant_iff | The singular controller supplies middle ta to the ciṇ test on the inserted cli.
theorem grant_iff (x : Input) : grant x = true ↔ Domain x := by
  have insert : PastStems.run PastStems.cli (PastStems.trial (empty x) .cli) = true ↔
      x.current = none := by
    rw [PastStems.exactCli.iff_spec]
    exact ⟨fun h => h.2.1,fun h => ⟨⟨.middle,.third,.sg,rfl⟩,h,gives ..⟩⟩
  have cin : PastStems.run PastStems.cin (PastStems.trial (entered x) .cin) = true := by
    apply (PastStems.exactCin.iff_spec _).mpr
    refine ⟨⟨rfl,rfl⟩,?_,gives ..⟩
    change PastStems.ActionOrObject (entered x)
    by_cases h : mode x = .acting
    · exact .inr (.inr (if_pos h))
    · exact .inr (.inl (if_neg h))
  simp only [grant,Bool.and_eq_true,eligible_iff,insert,cin,and_true,Domain]
  exact and_comm

/-- The denial retains cli. It opens a site for the default sic and
cannot itself be used as a pronounced substitute. -/
theorem fallback_iff (x : Input) : fallback x = true ↔ x.cutter = x.land := by
  rw [fallback,Bool.and_eq_true,PastStems.exactSelfVowel.iff_spec,
    PastStems.exactSic.iff_spec]
  have general : PastStems.Sic (PastStems.trial (withdrawn x) .sic) :=
    ⟨⟨⟨.middle,.third,.sg,rfl⟩,rfl⟩,gives ..⟩
  rw [and_iff_left general]
  have eq : (entered x).meaning = .objectAgent ↔ x.cutter = x.land := by
    change (if mode x = .acting then PastStems.Use.objectAgent else .object) = _ ↔ _
    by_cases h : x.cutter = x.land <;> simp [mode,h]
  constructor
  · exact fun h => eq.mp h.2.1
  · intro h
    exact ⟨⟨rfl,rfl⟩,eq.mpr h,⟨[.c "l"],.longU,rfl⟩,
      .inr ((PastStems.shape_iff _ _ _ _ (some .cin)).mp rfl)⟩

inductive Sign where
  | cin | sic
  deriving DecidableEq

structure Frame where
  expressed : Slot
  sign : Sign
  deriving DecidableEq

def slot (x : Input) (m : Mode) : Slot :=
  ⟨x.event,x.land,if m = .acting then .agent else .object⟩

def issue (x : Input) (s : Sign) : Mode × Frame :=
  (mode x,⟨slot x (mode x),s⟩)

def start (x : Input) : List (Mode × Frame) :=
  if grant x then [issue x .cin] ++ (if fallback x then [issue x .sic] else [])
  else []

def Licensing (x : Input) (m : Mode) (f : Frame) :=
  Domain x ∧ m = mode x ∧ f.expressed = slot x m ∧
    (f.sign = .cin ∨ x.cutter = x.land ∧ f.sign = .sic)

theorem choices (x : Input) : start x =
    if Domain x then [issue x .cin] ++
      (if x.cutter = x.land then [issue x .sic] else []) else [] := by
  simp only [start,grant_iff,fallback_iff]

theorem start_iff (x : Input) (m : Mode) (f : Frame) :
    (m,f) ∈ start x ↔ Licensing x m f := by
  rcases f with ⟨p,s⟩
  rw [choices]
  by_cases h : Domain x
  · by_cases b : m = mode x
    · subst m
      by_cases a : x.cutter = x.land <;>
        simp [h,a,issue,Licensing,and_assoc,and_or_left,or_and_right]
    · by_cases a : x.cutter = x.land <;> simp [h,a,issue,Licensing,b]
  · simp [h,Licensing]

def first : Pass Input Mode Frame where
  accepts := Domain
  allows := Licensing
  run := start
  checked := start_iff
  progress := by
    intro x
    exact ⟨fun h => ⟨mode x,⟨slot x (mode x),.cin⟩,h,rfl,rfl,.inl rfl⟩,
      fun ⟨_,_,h,_⟩ => h⟩

/-! Both signs expose an i of different provenance. Keep the sign
itself until grade, exposure of the glide, ta-luk and s-loss are settled. -/

def augSite (s : Sign) : AugmentChoices.Query :=
  let body := VedicAlternation.signBody (if s = .sic then .sic else .cin)
  {root := "lU",onset := body.headD ' ',out := 'i' :: body,
   affix := if s = .sic then .sic else .other, pada := .atma,
   category := if s = .cin ∨ StudyStem.ardha = true then .ardha else .other}

def body (s : Sign) :=
  let q := augSite s
  if AugmentChoices.defaultRun q then q.out else AugmentChoices.body q

theorem body_eq (s : Sign) : body s = if s = .cin then ['i'] else ['i','s'] := by
  have insert : AugmentChoices.defaultRun (augSite s) = true ↔ s = .sic := by
    rw [AugmentChoices.exactDefault.iff_spec]
    cases s
    · refine ⟨fun h => ?_,fun h => nomatch h⟩
      have no : ¬ AugmentChoices.Val 'i' := by unfold AugmentChoices.Val; decide
      exact (no h.1.2.2).elim
    · exact iff_of_true ⟨⟨rfl,by simp [augSite,StudyStem.ardha_true],
          by change AugmentChoices.Val 's'; unfold AugmentChoices.Val; decide⟩,rfl⟩ rfl
  simp only [body,insert]
  cases s <;> rfl

def gradeSite (s : Sign) (g : List Char) : VerbAlternation.Site :=
  {left := ['l'], trial := 'U', right := [], out := g,
   a := {cls := .ardha, text := body s, marks := if s = .cin then [.nn] else [],
         tag := if s = .cin then .cin else .other}}

def grade (s : Sign) : Option (List Char) :=
  let raised := 'l' :: VerbAlternation.vrddhi 'U'
  let plain := 'l' :: B175.guna 'U'
  if VerbAlternation.lastRun (gradeSite s raised) then some raised
  else if VerbAlternation.regularRun (gradeSite s plain) then some plain
  else none

theorem grade_eq (s : Sign) : grade s = some (if s = .cin then ['l','O'] else ['l','o']) := by
  have high : VerbAlternation.lastRun (gradeSite s ['l','O']) = true ↔ s = .cin := by
    rw [VerbAlternation.exactLast.iff_spec]
    cases s
    · exact iff_of_true ⟨.inr (.head _),rfl,⟨['O'],.inr (.inr (.inl ⟨by decide,rfl⟩)),rfl⟩⟩ rfl
    · simp [VerbAlternation.Last,VerbAlternation.Marked,gradeSite]
  have regular : VerbAlternation.regularRun (gradeSite s ['l','o']) = true := by
    apply (VerbAlternation.exactRegular.iff_spec _).mpr
    refine ⟨?_,rfl,⟨['o'],.inr (.inl ⟨.inr rfl,rfl⟩),rfl⟩⟩
    cases s <;> simp [VerbAlternation.Free,VerbAlternation.Verbal,gradeSite]
  change (if VerbAlternation.lastRun (gradeSite s ['l','O']) then some ['l','O']
    else if VerbAlternation.regularRun (gradeSite s ['l','o']) then some ['l','o']
    else none) = _
  rw [if_pos regular]
  simp only [high]
  cases s <;> rfl

/-- Reuse the ec contact of YuVuStem on the actual sign or augmented
sign. The remaining right side is kept separate for the s and t tests. -/
def expand (g b : List Char) : Option (List Char) :=
  if Sandhi.ac (YuVuStem.read b.head?) then
    (YuVuStem.pieces g).map fun z => g.dropLast ++ YuVuStem.write z
  else none

theorem expand_iff (g b r : List Char) : expand g b = some r ↔
    YuVuStem.Contact g b (r ++ b) := by
  rw [YuVuStem.contact_iff]
  by_cases h : Sandhi.ac (YuVuStem.read b.head?) = true
  · simp only [expand,h,YuVuStem.Onset,if_true,true_and,List.append_cancel_right_eq]
    cases YuVuStem.pieces g <;> simp [eq_comm]
  · simp [expand,h,YuVuStem.Onset]

def front (s : Sign) : Option (List Phone) := do
  let g ← grade s
  let r ← expand g (body s)
  let ps ← Phonemes.readSLP? (String.mk r)
  return ps.map Phonemes.to126

def left : Sign → List Phone
  | .cin => [.p .l,.aa,.p .v]
  | .sic => [.p .l,.p .a,.p .v]

-- connects: Panini.Certified.VerbAlternation | Panini.Whole.YuVuStem | front_eq | The grade imposed by the surviving sign feeds au or o to the ec expansion at its newly exposed vowel.
theorem front_eq (s : Sign) : front s = some (left s) := by
  have e : expand (if s = .cin then ['l','O'] else ['l','o']) (body s) =
      some (if s = .cin then ['l','A','v'] else ['l','a','v']) := by
    rw [expand_iff,YuVuStem.contact_iff,body_eq]
    cases s <;> exact ⟨rfl,_,rfl,rfl⟩
  simp only [front,grade_eq,Option.bind_some,e]
  cases s <;> rfl

def erases (s : Sign) (ts : List Phone) :=
  StemElisions.afterCin
    ⟨if s = .cin then .cin else .other,[ts.map PastContext.code],[.luk]⟩

theorem erases_iff (s : Sign) (ts : List Phone) : erases s ts = true ↔ s = .cin := by
  rw [erases,StemElisions.exactAfterCin.iff_spec]
  constructor
  · intro h
    cases s
    · rfl
    · cases h.1
  · rintro rfl
    exact ⟨rfl,_,[],rfl,rfl⟩

def sounds (s : Sign) (ps ts : List Phone) : Option (List Phone) := do
  let remaining := if erases s ts then [] else ts
  match body s with
  | ['i'] => return ps ++ [.p .i] ++ remaining
  | ['i','s'] =>
    let b := B186.Before.it (ps.map AoristWitness.oldPhone)
    guard (AoristWitness.survives b remaining)
    let before := b.sounds.map AoristWitness.newPhone
    return before ++ StudyStem.soundEnd (StudyStem.sibilant before remaining) remaining
  | _ => none

def verb (s : Sign) : Option String := do
  let ps ← front s
  let ts ← StudyStem.tail ps .eka
  let word ← sounds s ps ts
  AoristOverrides.finish .ordinary "" (String.mk (word.map PastContext.code))

def text : Sign → String
  | .cin => "alāvi"
  | .sic => "alaviṣṭa"

-- connects: Panini.Certified.StemElisions | Panini.Whole.AoristWitness | verb_eq | Luk after ciṇ removes ta while iṭ on the fallback path preserves s for contact with that very ending.
-- connects: Panini.Whole.StudyStem | Panini.Whole.AoristWitness | verb_eq | Supply the new lav plus iṭ environment to the third singular ending and retroflexion proofs.
theorem verb_eq (s : Sign) : verb s = some (text s) := by
  simp only [verb,front_eq,Option.bind_some,StudyStem.tail_eq,sounds,erases_iff,body_eq]
  cases s
  · rfl
  · simp only [reduceCtorEq,if_false,AoristWitness.before_s,
      (AoristWitness.loss_iff _ .eka).1,AoristWitness.contact]
    rfl

/-- The nominal slot is the expressed relation even after luk. -/
def noun (p : Slot) : List (Case × String) :=
  (PassiveWitness.rows p p .singular).flatMap fun c =>
    ((Paradigm.derive? "kedāra" .masc c 1).getD []).map fun w => (c,w)

theorem noun_eq (p : Slot) : noun p = [(.nom,"kedāraḥ")] := by
  simp only [noun,PassiveWitness.rows_eq,if_true,List.flatMap_singleton]
  rfl

abbrev Pair := String × String

def finish (f : Frame) : List (Case × Pair) :=
  (verb f.sign).toList.flatMap fun v =>
    (noun f.expressed).map fun (c,n) => (c,v,n)

def Spelling (f : Frame) (c : Case) (w : Pair) :=
  c = .nom ∧ w = (text f.sign,"kedāraḥ")

theorem finish_eq (f : Frame) : finish f = [(.nom,text f.sign,"kedāraḥ")] := by
  simp only [finish,verb_eq,noun_eq]
  rfl

def last : Pass Frame Case Pair where
  accepts _ := True
  allows := Spelling
  run := finish
  checked := by intro f c w; simp [finish_eq,Spelling]
  progress := by intro f; exact iff_of_true trivial ⟨_,_,rfl,rfl⟩

theorem feeds : first.Feeds last := fun _ _ _ _ => trivial

def grammar := first.chain last feeds

theorem trace_iff (x : Input) (m : Mode) (f : Frame) (c : Case) (w : Pair) :
    ((m,f,c),w) ∈ grammar.run x ↔ Licensing x m f ∧ Spelling f c w :=
  grammar.checked x (m,f,c) w

/-- Recover the fate of ta from the word. Its retention also recovers
the grammatical role, while its disappearance is compatible with both. -/
theorem read_back {x : Input} {m : Mode} {f : Frame} {c : Case} {w : Pair}
    (h : ((m,f,c),w) ∈ grammar.run x) :
    (erases f.sign (StudyStem.after .eka) = true ↔ w.1 = "alāvi") ∧
    (w.1 = "alaviṣṭa" → x.cutter = x.land ∧ f.expressed.role = .agent) ∧
    c = .nom := by
  obtain ⟨⟨_,hm,hp,hs⟩,hc,hw⟩ := (trace_iff ..).mp h
  rw [hw,erases_iff]
  refine ⟨?_,?_,hc⟩
  · cases f.sign <;> simp [text]
  · rcases hs with hcin | ⟨a,_⟩
    · simp [hcin,text]
    · exact fun _ => ⟨a,by simp [hp,hm,slot,mode,a]⟩

theorem continues {x : Input} {m : Mode} {f : Frame} (h : (m,f) ∈ start x) :
    ∃ c w, ((m,f,c),w) ∈ grammar.run x := first.continues last feeds h

theorem progress (x : Input) : Domain x ↔ grammar.run x ≠ [] := grammar.productive x

theorem outputs (x : Input) : grammar.outputs x =
    if Domain x then [("alāvi","kedāraḥ")] ++
      (if x.cutter = x.land then [("alaviṣṭa","kedāraḥ")] else []) else [] := by
  rw [grammar,Pass.outputs_chain]
  change ((start x).map Prod.snd).flatMap last.outputs = _
  rw [choices]
  have out (f : Frame) : last.outputs f = [(text f.sign,"kedāraḥ")] := by
    change (finish f).map Prod.snd = _
    rw [finish_eq]
    rfl
  split
  · split <;> simp [issue,out,text]
  · rfl

/-- The observable specification contains only evidence and isolated words. -/
def Result (x : Input) (w : Pair) :=
  Domain x ∧ (w = ("alāvi","kedāraḥ") ∨
    x.cutter = x.land ∧ w = ("alaviṣṭa","kedāraḥ"))

-- connects: Panini.Certified.ClassMarkers | Panini.Certified.PastStems | complete | The object comparison licenses a second sign exactly for self-action, whereas a separate cutter leaves only the inherited ciṇ.
-- connects: Panini.Certified.PastStems | Panini.Whole.AoristWitness | complete | The declined ciṇ retains cli for sic and passes iṭ and the overt middle ending to the contact calculation.
-- connects: Panini.Whole.PassiveWitness | Panini.Whole.YuVuStem | complete | Both expansions retain the same expressed singular controller through nominal realization, including the branch with silent ta.
theorem complete (x : Input) (w : Pair) : w ∈ grammar.outputs x ↔ Result x w := by
  rw [outputs]
  by_cases h : Domain x
  · by_cases a : x.cutter = x.land <;> simp [Result,h,a]
  · simp [Result,h]

/-- Finite comparison scans, one vacant slot and two tests of the
possible signs. Each sign has one forward realization and no retry. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 2 ∧
    ((grammar.run x).length = 2 ↔ Domain x ∧ x.cutter = x.land) := by
  have size : (grammar.run x).length = (grammar.outputs x).length := by simp [Pass.outputs]
  rw [size,outputs]
  by_cases h : Domain x
  · by_cases a : x.cutter = x.land <;> simp [h,a]
  · simp [h]

/-- The surface overlap is exactly the ciṇ word. An arbitrary distinct
cutter cannot inherit the sic branch even with the very same comparison. -/
theorem overlap (x : Input) (h : Domain x) (a : x.cutter = x.land)
    (k : Nat) (hk : k ≠ x.land) (w : Pair) :
    (w ∈ grammar.outputs x ∧ w ∈ grammar.outputs {x with cutter := k}) ↔
      w = ("alāvi","kedāraḥ") := by
  have d : Domain {x with cutter := k} :=
    ⟨h.1,h.2.1,h.2.2.1,fun e => (hk e).elim⟩
  rw [outputs,outputs,if_pos h,if_pos a,if_pos d,if_neg hk]
  simp
  exact Or.inl

def field : Input :=
  {event := 8,land := 3,cutter := 3,bearer := 3,
   comparisons := [("lūñ",⟨3,.object,"reaping",3⟩)]}

theorem attested_and_predicted :
    grammar.outputs field = [("alāvi","kedāraḥ"),("alaviṣṭa","kedāraḥ")] ∧
    grammar.outputs {field with cutter := 4} = [("alāvi","kedāraḥ")] := by
  simp only [outputs]
  exact ⟨rfl,rfl⟩

theorem controls :
    grammar.outputs {field with comparisons := [("lūñ",⟨3,.instrument,"reaping",3⟩)]} = [] ∧
    grammar.outputs {field with comparisons := [("chid",⟨3,.object,"reaping",3⟩)]} = [] ∧
    grammar.outputs {field with bearer := 4} = [] ∧
    grammar.outputs {field with current := some .sic} = [] ∧
    grammar.outputs {field with count := 2} = [] ∧
    ("alāvi","kedāram") ∉ grammar.outputs field ∧
    ("alāvita","kedāraḥ") ∉ grammar.outputs field ∧
    ("alāviṣṭa","kedāraḥ") ∉ grammar.outputs field ∧
    ("alavita","kedāraḥ") ∉ grammar.outputs field := by
  simp only [outputs]
  decide

end Panini.Whole.ActObject
