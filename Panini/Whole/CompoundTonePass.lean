import Panini.Whole.TurnTone
import Panini.Certified.AccentDomains
import Panini.Certified.FirstAccent

/-!
# Which accent remains when a lexical stem becomes a compound member?

The two ordered members already form a tatpuruṣa or a bahuvrīhi. As in
Certified.CompoundPitch, keys are IAST identities, and each nonempty
vowel tier is prior to junction and recitation. The whole citation label
can differ from the unjoined members. Formation, number of vowel slots,
semantic evidence, original kṛt core and markers, lexical additions,
nadī designation and sources of actual second-member vṛddhi are input.

1. Compute the left lexical contour under the readings of 6.1.160 and
   203 in Certified.AccentDomains. Fall back to the supplied lexical
   pitch when neither analysis applies. Preserve separate evidence if
   contextual extensions of the open class give both.
2. In the absence of more specific grounds, take the lexical first pitch
   in a marked bahuvrīhi, or the compound-final high otherwise. For a
   gati with a kṛt apply the second-member background of 139 and the
   kta case of 144, subject to immediate retention in 49–50. The īṣad
   option at 54 takes the underived quality reading.
3. Apply the special placements of 81, 105–109, 112, 147 and 184. Resolve
   their inherited position on the actual recipient address. Competing
   special grounds remain visible as separate proposals. We assume no
   incompatible specials or other overriding rules in linguistic use.

This fragment excludes su and comparison exceptions to object kta, other
special kṛt classes of 144, and the further exceptions mentioned in
Certified.FurtherPitch on 106–108. It tests one gati with no earlier
members. Intervening material is part of the right span. TurnTone covers
different kṛts, GatiTone the su contrast, DirectionName 103–104.
FirstToneChoice studies other grounds for first-member retention.

Evidence is the Puṣpā Kāśikā and the local readings in the two cited
Certified modules, including the separate censure use of 108, gaṇasūtra
174 for 81 and the open lists of 147 and 184.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.53.htm
-/

namespace Panini.Whole.CompoundTonePass

open Certified CompoundPitch
open TurnTone (convert toFinal)
open FinalAccent (Mode)

abbrev Tier := List FinalAccent.Pitch

/-- The inherited instructions for recipients in the fragment. The
neutral value outside these windows is never used to realize a result.
The middle window uses the unmodified lexical reading for 139 only. -/
def route (j : Nat) : Mode :=
  if AccentDomains.transmit AccentDomains.second
      {destination := j, proposed := [.second,.initial]} &&
      FurtherPitch.send FurtherPitch.initialHigh {toRule := j, result := [.udatta]}
    then .rightFirst
  else if AccentDomains.transmit AccentDomains.second
      {destination := j, proposed := [.second]} then
    if AccentDomains.transmit AccentDomains.last
        {destination := j, prior := [.second], proposed := [.second,.final,.high]}
    then .rightLast else .natural
  else if FurtherPitch.send FurtherPitch.initialHigh
      {toRule := j, result := [.initial,.udatta]} then .leftFirst
  else if FurtherPitch.send FurtherPitch.initialHigh {toRule := j, result := [.udatta]} &&
      FurtherPitch.send FurtherPitch.lastMemberVowel
        {toRule := j, given := [.udatta], result := [.udatta,.final]} then .leftLast
  else .prior

def position (j : Nat) : Mode :=
  if 111 < j ∧ j < 137 then .rightFirst
  else if 137 ≤ j ∧ j ≤ 199 then
    if 143 < j then .rightLast else .natural
  else if 64 < j ∧ j < 92 then .leftFirst
  else if 92 < j ∧ j < 111 then .leftLast
  else .prior

-- connects: Panini.Certified.FurtherPitch | Panini.Certified.AccentDomains | route_eq | Determine the target member and position by combining the different lifetimes of four instructions.
theorem route_eq (j : Nat) : route j = position j := by
  simp [route,position,AccentDomains.exactSecond.iff_spec,AccentDomains.Second,
    AccentDomains.exactLast.iff_spec,AccentDomains.Last,
    FurtherPitch.exactInitialHigh.iff_spec,FurtherPitch.InitialHigh,
    FurtherPitch.exactLastMemberVowel.iff_spec,FurtherPitch.LastMemberVowel]
  repeat
    first | rfl | omega | split

structure Input where
  left : Member
  right : Member
  whole : String := ""
  bahu : Bool := false
  named : Bool := false
  censure : Bool := false
  direction : FurtherPitch.DirectionUse := .other
  grades : List FurtherPitch.Source := []
  labels : List String := []
  leftSense : FinalAccent.Sense := .other
  formation : Option (String × String) := none
  reproaches : List String := []
  growthList : List AccentDomains.Record := []
  dryList : List AccentDomains.Record := []
  quality : Bool := false
  verbId : Nat := 0
  gatiOf : Option Nat := none
  intervening : List String := []
  root : String := ""
  affix : Option FurtherPitch.Krt := none
  role : Role := .other
  leftAffix : String := ""
  leftRoot : String := ""
  meaning : AccentDomains.Meaning := .other
  preverbs : List String := []
  vedic : Bool := false
  inSaman : Bool := false
  actionCensured : Bool := false
  leftNamed : Bool := false
  agreement : Bool := false
  bullList : List AccentDomains.Record := []

/-! ## The lexical stage -/

inductive Lex where
  | endHigh | startHigh | given
  deriving DecidableEq

def single (i : Input) (z : Tier) : AccentDomains.Single :=
  {m := convert i.left, suffixName := i.leftAffix, root := i.leftRoot,
   meaning := i.meaning, preverbs := i.preverbs, vedic := i.vedic, inSaman := i.inSaman,
   actionCensured := i.actionCensured, named := i.leftNamed, agreement := i.agreement,
   further := i.bullList, tones := z}

def peak : Beat := ⟨.high,.low⟩
def dim : Beat := ⟨.low,.low⟩

def revoice (m : Member) : Lex → Member
  | .given => m
  | .startHigh => ⟨m.key,peak,List.replicate m.tail.length dim⟩
  | .endHigh => match m.tail with
    | [] => ⟨m.key,peak,[]⟩
    | _ :: ts => ⟨m.key,dim,List.replicate ts.length dim ++ [peak]⟩

def lexPitch (m : Member) := (convert m).all.map FinalAccent.Slot.lexical

theorem stable (m : Member) (l : Lex) :
    (revoice m l).key = m.key ∧ (revoice m l).tail.length = m.tail.length := by
  cases l <;> cases h : m.tail <;> simp [revoice,h]

private theorem low (n : Nat) (z : Tier) :
    FinalAccent.Low n z ↔ z = List.replicate n .low := List.eq_replicate_iff.symm

theorem end_high (m : Member) (z : Tier) :
    FinalAccent.Final (convert m) z ↔ z = lexPitch (revoice m .endHigh) := by
  cases h : m.tail <;>
    simp [FinalAccent.Final,low,lexPitch,revoice,FinalAccent.Member.all,
      convert,h,dim,peak,TurnTone.slot,toFinal,List.replicate_succ]

theorem start_high (m : Member) (z : Tier) :
    FinalAccent.Initial (convert m) z ↔ z = lexPitch (revoice m .startHigh) := by
  simp [FinalAccent.Initial,low,lexPitch,revoice,FinalAccent.Member.all,
    convert,dim,peak,TurnTone.slot,toFinal]

def glean (i : Input) :=
  AccentDomains.glean (single i (lexPitch (revoice i.left .endHigh)))

def bull (i : Input) :=
  AccentDomains.bull (single i (lexPitch (revoice i.left .startHigh)))

def Glean (i : Input) := ∃ z, AccentDomains.Glean (single i z)
def Bull (i : Input) := ∃ z, AccentDomains.Bull (single i z)

theorem glean_iff (i : Input) : glean i = true ↔ Glean i := by
  rw [glean,AccentDomains.exactGlean.iff_spec]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨z,h⟩
    have e := (end_high i.left z).mp h.2
    exact e ▸ h

theorem bull_iff (i : Input) : bull i = true ↔ Bull i := by
  rw [bull,AccentDomains.exactBull.iff_spec]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨z,h⟩
    have e := (start_high i.left z).mp h.2
    exact e ▸ h

def source (i : Input) : Lex → Bool
  | .endHigh => glean i
  | .startHigh => bull i
  | .given => !(glean i || bull i)

def Source (i : Input) : Lex → Prop
  | .endHigh => Glean i
  | .startHigh => Bull i
  | .given => ¬(Glean i ∨ Bull i)

theorem source_iff (i : Input) (l : Lex) : source i l = true ↔ Source i l := by
  cases l <;> simp only [source,Source,Bool.not_eq_true',Bool.eq_false_iff,
    Ne,Bool.or_eq_true,glean_iff,bull_iff]

def prepared (i : Input) (l : Lex) : Input := {i with left := revoice i.left l}

/-! ## Present the same boundary to both local pitch interfaces -/

def info (i : Input) : FurtherPitch.Info :=
  {b := {x := i.left, y := i.right, named := i.named,
         intent := if i.censure then .disparagement else .neutral,
         form := if i.bahu then .bahuvrihi else .other,
         secondAffix := match i.affix with
           | some k => .other k.key
           | none => .none}
   direction := i.direction, grades := i.grades, lastLabels := i.labels,
   qualityMeaning := i.quality, tatpurusa := !i.bahu}

def frame (i : Input) : FinalAccent.Frame :=
  {left := convert i.left, right := convert i.right,
   kind := if i.bahu then .bahuvrihi else .tatpurusa, whole := i.whole,
   named := i.named, censure := i.censure, leftSense := i.leftSense,
   gati := i.gatiOf == some i.verbId,
   rightAffix := i.affix.map fun a => if a.key == "kta" then .kta else .other a.key}

def seek (i : Input) (a : Accent) : FurtherPitch.Claim :=
  ⟨info i,score (info i).b a⟩

def target (i : Input) (m : Mode) : FinalAccent.Query :=
  ⟨frame i,FinalAccent.score (frame i) m⟩

def citation (i : Input) : FurtherPitch.Citation :=
  ⟨i.whole,i.reproaches,seek i .initial⟩

def growth (i : Input) : AccentDomains.Example :=
  ⟨target i .rightLast,i.growthList⟩

def dry (i : Input) : AccentDomains.Privative :=
  ⟨⟨target i .rightLast,i.dryList⟩,i.formation⟩

/-- The two lexical classes have different diagnostics. In particular
the extended list cannot bypass the formation restriction on niṣkālaka. -/
def DryGround (i : Input) :=
  let b := frame i
  (b.kind = .tatpurusa ∨ b.kind = .bahuvrihi) ∧
   ((b.whole = "niṣkālaka" ∧ b.kind = .tatpurusa ∧ i.formation = some ("kāla","kan")) ∨
    (b.whole = "dustarīpa" ∧ b.kind = .tatpurusa ∧ b.censure = true) ∨
    (b.whole ≠ "niṣkālaka" ∧ b.whole ≠ "dustarīpa" ∧
     ((b.left.key = "pari" ∧ b.right.key ∈ AccentDomains.pariKeys) ∨
       AccentDomains.Known AccentDomains.dryKeys i.dryList b.whole)))

def RiderGround (i : Input) :=
  i.whole ∈ FurtherPitch.yuktarohi ∨ (i.bahu = false ∧ i.censure = true ∧
    (i.whole ∈ CompoundScope.reproaches ∨ i.whole ∈ i.reproaches))

theorem rider_iff (i : Input) : FurtherPitch.rider (citation i) = true ↔ RiderGround i := by
  rw [FurtherPitch.exactRider.iff_spec]
  cases hc : i.censure <;>
    simp [FurtherPitch.Rider,FurtherPitch.Effect,realizes_iff,
      FurtherPitch.ReproachEntry,FurtherPitch.yuktarohi,RiderGround,citation,seek,info,hc,or_assoc]

theorem dry_iff (i : Input) : AccentDomains.dry (dry i) = true ↔ DryGround i := by
  rw [AccentDomains.exactDry.iff_spec]
  simp [AccentDomains.Dry,DryGround,AccentDomains.pariKeys,dry,target,FinalAccent.pattern_iff]

def place (j : Nat) (b : Bool) := if b then [j] else []

private theorem mem_place (j k : Nat) (b : Bool) :
    j ∈ place k b ↔ j = k ∧ b = true := by cases b <;> simp [place]

/-- All successful special proposals are collected on one input. A
name can also be disparaging. Neither fact excludes the other. -/
def special (i : Input) : List Nat :=
  let q := seek i .final
  place 81 (FurtherPitch.rider (citation i)) ++
  place 105 (FurtherPitch.propose FurtherPitch.grade .final q) ++
  place 106 (FurtherPitch.propose FurtherPitch.universal .final q) ++
  place 107 (FurtherPitch.propose FurtherPitch.threeNames .final q) ++
  place 108 (FurtherPitch.propose FurtherPitch.contempt .final q) ++
  place 109 (FurtherPitch.propose FurtherPitch.kinsman .final q) ++
  place 112 (FinalAccent.run .rightFirst FinalAccent.earMark (target i .rightFirst)) ++
  place 147 (AccentDomains.growth (growth i)) ++
  place 184 (AccentDomains.dry (dry i))

def Special (i : Input) (j : Nat) :=
  let d := info i
  let b := frame i
  (j = 81 ∧ RiderGround i) ∨
  (j = 105 ∧ (d.b.x.key = "sarva" ∨ FurtherPitch.Directional d) ∧
    ∃ s ∈ d.grades, s.chapter = 7 ∧ s.quarter = 3 ∧ 10 < s.rule ∧ s.rule < 32) ∨
  (j = 106 ∧ d.b.form = .bahuvrihi ∧ d.b.x.key = "viśva" ∧ d.b.named = true) ∨
  (j = 107 ∧ FurtherPitch.ThreeHeads d ∧ d.b.named = true) ∨
  (j = 108 ∧ FurtherPitch.ThreeHeads d ∧ d.b.intent = .disparagement) ∨
  (j = 109 ∧ d.b.form = .bahuvrihi ∧ d.b.y.key = "bandhu" ∧ "nadī" ∈ d.lastLabels) ∨
  (j = 112 ∧ b.kind = .bahuvrihi ∧ b.right.key = "karṇa" ∧
    (b.leftSense = .colour ∨ b.leftSense = .livestockMark)) ∨
  (j = 147 ∧ AccentDomains.Known AccentDomains.increased i.growthList b.whole ∧
    b.rightAffix = some .kta) ∨
  (j = 184 ∧ DryGround i)

theorem special_iff (i : Input) (j : Nat) : j ∈ special i ↔ Special i j := by
  simp only [special,List.mem_append,mem_place,rider_iff,dry_iff,
    FurtherPitch.exactGrade.iff_spec,FurtherPitch.exactUniversal.iff_spec,
    FurtherPitch.exactThreeNames.iff_spec,FurtherPitch.exactContempt.iff_spec,
    FurtherPitch.exactKinsman.iff_spec,FinalAccent.exactEarMark.iff_spec,
    AccentDomains.exactGrowth.iff_spec,FurtherPitch.Grade,FurtherPitch.Universal,
    FurtherPitch.ThreeNames,FurtherPitch.Contempt,FurtherPitch.Kinsman,FinalAccent.Assign,
    AccentDomains.Growth,FurtherPitch.Effect,realizes_iff,FinalAccent.pattern_iff,
    seek,growth,target,and_true,or_assoc,Special]

theorem special_not_empty (i : Input) : special i ≠ [] ↔ ∃ j, Special i j := by
  simp only [← special_iff]
  cases special i <;> simp

/-! ## Retention and the backgrounds that it displaces -/

def mark : FinalAccent.Pitch → Option Batch.B134.Pitch
  | .low => none | .high => FirstAccent.high | .svarita => FirstAccent.falling

def marked (i : Input) := ∃ p ∈ lexPitch i.left, p ≠ FinalAccent.Pitch.low

theorem marks (ps : Tier) :
    (∃ t, some t ∈ ps.map mark) ↔ ∃ p ∈ ps, p ≠ FinalAccent.Pitch.low := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨p,hp,e⟩ := List.mem_map.mp h
    exact ⟨p,hp,fun l => by simp [l,mark] at e⟩
  · rintro ⟨p,h,n⟩
    cases p with
    | low => exact (n rfl).elim
    | high => exact ⟨.udatta,List.mem_map.mpr ⟨.high,h,rfl⟩⟩
    | svarita => exact ⟨.svarita,List.mem_map.mpr ⟨.svarita,h,rfl⟩⟩

def inherited (i : Input) : FirstAccent.Query :=
  let a := (lexPitch i.left).map mark
  ⟨{first := i.left.key, second := i.right.key,
    kind := if i.bahu then .bahuvrihi else .dependent},
   a,i.right.all.length,a ++ List.replicate i.right.all.length none⟩

def possessive (i : Input) :=
  FirstAccent.run FirstAccent.possessive .retain (inherited i)

theorem possessive_iff (i : Input) : possessive i = true ↔ i.bahu = true ∧ marked i := by
  cases h : i.bahu <;>
    simp [possessive,FirstAccent.exactPossessive.iff_spec,FirstAccent.Possessive,
      FirstAccent.Event,FirstAccent.Realizes,FirstAccent.Preserved,FirstAccent.low_iff,
      inherited,marks,marked,h,-List.mem_map]

def derivation (i : Input) : FurtherPitch.Derivation :=
  {focus := i.left, derivative := i.right, affix := i.affix, root := i.root,
   gatiOf := i.gatiOf, verbId := i.verbId, intervening := i.intervening,
   meaning := i.role, tones := score (info i).b .lexical}

def gati (i : Input) :=
  !i.bahu && (FurtherPitch.applyGati FurtherPitch.passiveGati false (derivation i) ||
    FurtherPitch.applyGati FurtherPitch.markedT false (derivation i))

def RetainingGati (i : Input) :=
  i.bahu = false ∧ i.gatiOf = some i.verbId ∧ i.intervening = [] ∧
    (((∃ a, i.affix = some a ∧ a.key = "kta") ∧ i.role = .object) ∨
     (∃ a t, i.affix = some a ∧ a.core.toList = 't' :: t ∧ 'n' ∈ a.markers ∧ a.core ≠ "tu"))

theorem gati_iff (i : Input) : gati i = true ↔ RetainingGati i := by
  have voice : FurtherPitch.Voice (derivation i) false :=
    (FurtherPitch.voice_iff ..).mpr rfl
  simp only [gati,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,
    FurtherPitch.exactPassiveGati.iff_spec,FurtherPitch.exactMarkedT.iff_spec,
    FurtherPitch.PassiveGati,FurtherPitch.MarkedT,voice,and_true]
  simp only [FurtherPitch.Accompanying,FurtherPitch.Entered,derivation,RetainingGati,and_or_left,and_assoc]

def slight (i : Input) := FurtherPitch.slight (seek i .lexical)

def Slight (i : Input) :=
  i.bahu = false ∧ i.left.key = "īṣad" ∧ i.quality = true ∧ i.affix = none

theorem slight_iff (i : Input) : slight i = true ↔ Slight i := by
  cases ha : i.affix <;>
    simp [slight,FurtherPitch.exactSlight.iff_spec,FurtherPitch.Slight,FurtherPitch.Effect,
      realizes_iff,seek,info,Slight,ha]

def kta (i : Input) :=
  FinalAccent.run .rightLast FinalAccent.eight (target i .rightLast)

def derivative (i : Input) :=
  FinalAccent.run .natural FinalAccent.derivative (target i .natural)

def Kta (i : Input) :=
  i.bahu = false ∧ i.gatiOf = some i.verbId ∧ ∃ a, i.affix = some a ∧ a.key = "kta"

def Derivative (i : Input) :=
  i.bahu = false ∧ i.gatiOf = some i.verbId ∧ ∃ a, i.affix = some a

theorem kta_iff (i : Input) : kta i = true ↔ Kta i := by
  cases hb : i.bahu <;> cases ha : i.affix with
  | none =>
    simp [kta,FinalAccent.exactEight.iff_spec,FinalAccent.Assign,FinalAccent.Eight,
      FinalAccent.Connected,FinalAccent.pattern_iff,target,frame,Kta,ha,hb]
  | some a =>
    by_cases eq : a.key = "kta" <;>
      simp [kta,FinalAccent.exactEight.iff_spec,FinalAccent.Assign,FinalAccent.Eight,
        FinalAccent.Connected,FinalAccent.pattern_iff,target,frame,Kta,ha,hb,eq]

theorem derivative_iff (i : Input) : derivative i = true ↔ Derivative i := by
  cases hb : i.bahu <;> cases ha : i.affix <;>
    simp [derivative,FinalAccent.exactDerivative.iff_spec,FinalAccent.Assign,
      FinalAccent.Connected,FinalAccent.pattern_iff,target,frame,Derivative,ha,hb]

inductive Result where
  | retained | ordinary | placed (recipient : Nat)
  deriving DecidableEq

def background (i : Input) : List Result :=
  if slight i then [.retained,.ordinary]
  else if possessive i || gati i then [.retained]
  else if kta i then [.placed 144]
  else if derivative i then [.placed 139]
  else [.ordinary]

def Keeps (i : Input) := (i.bahu = true ∧ marked i) ∨ RetainingGati i

def Background (i : Input) (t : Result) :=
  (t = .retained ∧ (Keeps i ∨ Slight i)) ∨ (t = .ordinary ∧ Slight i) ∨
  (¬Keeps i ∧ ¬Slight i ∧
    ((t = .placed 144 ∧ Kta i) ∨ (t = .placed 139 ∧ Derivative i ∧ ¬Kta i) ∨
     (t = .ordinary ∧ ¬Kta i ∧ ¬Derivative i)))

theorem background_iff (i : Input) (t : Result) :
    t ∈ background i ↔ Background i t := by
  have keep : (possessive i || gati i) = true ↔ Keeps i := by
    rw [Bool.or_eq_true,possessive_iff,gati_iff,Keeps]
  by_cases s : Slight i
  · simp only [background,if_pos ((slight_iff i).mpr s)]
    simp [Background,s]
  rw [background,if_neg (mt (slight_iff i).mp s)]
  by_cases k : Keeps i
  · rw [if_pos (keep.mpr k)]
    simp [Background,s,k]
  rw [if_neg (mt keep.mp k)]
  by_cases a : Kta i <;> by_cases b : Derivative i <;>
    simp [kta_iff,derivative_iff,Background,s,k,a,b]

def results (i : Input) :=
  if (special i).isEmpty then background i else (special i).map Result.placed

def ResultOf (i : Input) (t : Result) :=
  (∃ j, Special i j ∧ .placed j = t) ∨ (¬(∃ j, Special i j) ∧ Background i t)

theorem results_iff (i : Input) (t : Result) : t ∈ results i ↔ ResultOf i t := by
  by_cases h : special i = []
  · have n : ∀ j, ¬Special i j := by simp [← special_iff,h]
    simp [results,h,background_iff,ResultOf,n]
  · simp [results,h,ResultOf,(special_not_empty i).mp h,special_iff]

/-! ## Generating and recognizing complete derivations -/

def emit (i : Input) : Result → Tier
  | .retained => lexPitch i.left ++ FinalAccent.mute (convert i.right).all
  | .ordinary => FinalAccent.score (frame i) .rightLast
  | .placed j => FinalAccent.score (frame i) (route j)

def Realized (i : Input) (z : Tier) : Result → Prop
  | .retained => ∃ l r, z = l ++ r ∧
      FinalAccent.Copies FinalAccent.Slot.lexical (convert i.left) l ∧
      FinalAccent.Low i.right.all.length r
  | .ordinary => FinalAccent.Pattern .rightLast (frame i) z
  | .placed j => FinalAccent.Pattern (position j) (frame i) z

private theorem mute_eq (xs : List FinalAccent.Slot) :
    FinalAccent.mute xs = List.replicate xs.length .low := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change FinalAccent.Pitch.low :: FinalAccent.mute xs = _
    rw [ih,List.length_cons,List.replicate_succ]

private theorem matching (xs : List FinalAccent.Slot) (z : Tier) :
    FinalAccent.Matches FinalAccent.Slot.lexical xs z ↔ z = xs.map FinalAccent.Slot.lexical := by
  induction xs generalizing z with
  | nil => cases z <;> simp [FinalAccent.Matches]
  | cons x xs ih => cases z <;> simp [FinalAccent.Matches,ih]

theorem emit_iff (i : Input) (t : Result) (z : Tier) :
    emit i t = z ↔ Realized i z t := by
  cases t with
  | ordinary => rw [Realized,FinalAccent.pattern_iff,emit,eq_comm]
  | placed j =>
    rw [Realized,FinalAccent.pattern_iff,emit,route_eq,eq_comm]
  | retained =>
    have count : (convert i.right).all.length = i.right.all.length := by
      simp [convert,FinalAccent.Member.all,Member.all]
    simp [emit,Realized,lexPitch,FinalAccent.Copies,matching,low,mute_eq,count,eq_comm]

def paths (i : Input) := ([Lex.endHigh,.startHigh,.given]).filter (source i)

theorem paths_iff (i : Input) (l : Lex) : l ∈ paths i ↔ Source i l := by
  have listed : l ∈ [Lex.endHigh,.startHigh,.given] := by cases l <;> decide
  rw [paths,List.mem_filter,source_iff,and_iff_right listed]

abbrev Trace := Lex × Result

def run (i : Input) : List (Trace × Tier) :=
  (paths i).flatMap fun l =>
    let b := prepared i l
    (results b).map fun t => ((l,t),emit b t)

def Allows (i : Input) (a : Trace) (z : Tier) :=
  Source i a.1 ∧ ResultOf (prepared i a.1) a.2 ∧ Realized (prepared i a.1) z a.2

-- connects: Panini.Certified.AccentDomains | Panini.Certified.FurtherPitch | exact_run | Derive the first lexical contour and compare it with the inherited positions of special compound prescriptions.
-- connects: Panini.Certified.FirstAccent | Panini.Certified.FinalAccent | exact_run | A marked lexical reading survives in a bahuvrīhi only in the absence of a specific assignment.
theorem exact_run (i : Input) (a : Trace) (z : Tier) :
    (a,z) ∈ run i ↔ Allows i a z := by
  obtain ⟨l,t⟩ := a
  simp only [run,List.mem_flatMap,paths_iff,List.mem_map,results_iff,
    Prod.mk.injEq,emit_iff,Allows]
  constructor
  · rintro ⟨_,s,_,r,⟨rfl,rfl⟩,e⟩
    exact ⟨s,r,e⟩
  · exact fun ⟨s,r,e⟩ => ⟨l,s,t,r,⟨rfl,rfl⟩,e⟩

theorem continues (i : Input) (l : Lex) (hl : Source i l) :
    ∃ t z, ((l,t),z) ∈ run i := by
  let b := prepared i l
  have p : ∃ t, ResultOf b t := by
    by_cases h : ∃ j, Special b j
    · obtain ⟨j,s⟩ := h
      exact ⟨.placed j,.inl ⟨j,s,rfl⟩⟩
    have base : ∃ t, t ∈ background b := by
      unfold background
      repeat first | exact ⟨_,List.mem_cons_self⟩ | split
    obtain ⟨t,ht⟩ := base
    exact ⟨t,.inr ⟨h,(background_iff ..).mp ht⟩⟩
  obtain ⟨t,ht⟩ := p
  exact ⟨t,emit b t,(exact_run ..).mpr ⟨hl,ht,(emit_iff ..).mp rfl⟩⟩

theorem progress (i : Input) : True ↔ ∃ a z, Allows i a z := by
  have s : ∃ l, Source i l := by
    by_cases g : Glean i
    · exact ⟨.endHigh,g⟩
    by_cases b : Bull i
    · exact ⟨.startHigh,b⟩
    exact ⟨.given,not_or.mpr ⟨g,b⟩⟩
  obtain ⟨l,hl⟩ := s
  obtain ⟨t,z,h⟩ := continues i l hl
  exact iff_of_true trivial ⟨(l,t),z,(exact_run ..).mp h⟩

def pass : Pass Input Trace Tier := ⟨fun _ => True,Allows,run,exact_run,progress⟩

theorem length_preserved (i : Input) (a : Trace) (z : Tier) (h : (a,z) ∈ run i) :
    z.length = i.left.all.length + i.right.all.length := by
  obtain ⟨l,t⟩ := a
  obtain ⟨_,_,hz⟩ := (exact_run ..).mp h
  rw [← (emit_iff ..).mpr hz]
  have len (m : Mode) : (FinalAccent.score (frame (prepared i l)) m).length =
      i.left.all.length + i.right.all.length := by
    cases m <;>
      simp [FinalAccent.score,FinalAccent.mute,frame,prepared,FinalAccent.Member.all,
        Member.all,convert,(stable i.left l).2] <;> omega
  cases t with
  | placed j => exact len (route j)
  | ordinary => exact len .rightLast
  | retained =>
    simp [emit,lexPitch,FinalAccent.mute,prepared,FinalAccent.Member.all,
      Member.all,convert,(stable i.left l).2]
    omega

/-! ## When the lexical derivation is audible

Applicability of the special placements depends on the first key
and its analysis, never on its pitch. The stronger claim about the
audible output requires the destination to fall in a placement window.
It would be false for a general instruction copying both lexical tiers. -/

theorem grounds_stable (i : Input) (l : Lex) (j : Nat) :
    Special (prepared i l) j ↔ Special i j := by
  simp [Special,RiderGround,DryGround,FurtherPitch.ThreeHeads,FurtherPitch.Directional,
    info,frame,prepared,convert,(stable i.left l).1]

private theorem placement {i : Input} {j : Nat} (h : Special i j) :
    position j = .leftFirst ∨ position j = .leftLast ∨
    position j = .rightFirst ∨ position j = .rightLast := by
  unfold Special at h
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ |
    ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide

theorem override_iff (i : Input) (l : Lex) (j : Nat) (z : Tier) (h : Special i j) :
    ((l,.placed j),z) ∈ run i ↔
      Source i l ∧ FinalAccent.Pattern (position j) (frame i) z := by
  have hit : ResultOf (prepared i l) (.placed j) :=
    .inl ⟨j,(grounds_stable i l j).mpr h,rfl⟩
  rw [exact_run]
  change Source i l ∧ ResultOf (prepared i l) (.placed j) ∧
    Realized (prepared i l) z (.placed j) ↔ _
  rw [and_iff_right hit,Realized,FinalAccent.pattern_iff,FinalAccent.pattern_iff]
  rcases placement h with e|e|e|e <;>
    simp [e,FinalAccent.score,mute_eq,frame,prepared,convert,FinalAccent.Member.all,
      (stable i.left l).2]

theorem retained_iff (i : Input) (l : Lex) (z : Tier) (hb : i.bahu = true) :
    ((l,.retained),z) ∈ run i ↔
      Source i l ∧ ¬(∃ j, Special i j) ∧ marked (prepared i l) ∧
      z = lexPitch (revoice i.left l) ++ FinalAccent.mute (convert i.right).all := by
  rw [exact_run]
  have b : (prepared i l).bahu = true := hb
  change Source i l ∧ ResultOf (prepared i l) .retained ∧
    Realized (prepared i l) z .retained ↔ _
  rw [← emit_iff,emit,eq_comm (b := z)]
  have g : (∃ j, Special (prepared i l) j) ↔ ∃ j, Special i j := by
    simp only [grounds_stable]
  simp [ResultOf,Background,Keeps,Slight,RetainingGati,b,g,and_assoc]
  exact fun _ _ _ => Iff.rfl

/-- In particular, a newly derived final udātta survives in the first
member of a bahuvrīhi exactly when no special ground displaces it. -/
theorem glean_survives (i : Input) (z : Tier) (hb : i.bahu = true) :
    ((.endHigh,.retained),z) ∈ run i ↔
      Glean i ∧ ¬(∃ j, Special i j) ∧ FinalAccent.Pattern .leftLast (frame i) z := by
  have eq : lexPitch (revoice i.left .endHigh) =
      List.replicate (convert i.left).rest.length .low ++ [FinalAccent.Pitch.high] :=
    ((end_high i.left _).mp ⟨_,rfl,(low ..).mpr rfl⟩).symm
  have h : marked (prepared i .endHigh) := by
    refine ⟨.high,?_,by decide⟩
    change FinalAccent.Pitch.high ∈ lexPitch (revoice i.left .endHigh)
    rw [eq]
    simp
  rw [retained_iff i _ _ hb,and_iff_right h,eq,FinalAccent.pattern_iff]
  simp [Source,FinalAccent.score,frame,mute_eq]

theorem bull_survives (i : Input) (z : Tier) (hb : i.bahu = true) :
    ((.startHigh,.retained),z) ∈ run i ↔
      Bull i ∧ ¬(∃ j, Special i j) ∧ FinalAccent.Pattern .leftFirst (frame i) z := by
  have eq : lexPitch (revoice i.left .startHigh) =
      FinalAccent.Pitch.high :: List.replicate (convert i.left).rest.length .low :=
    ((start_high i.left _).mp ⟨_,rfl,(low ..).mpr rfl⟩).symm
  have h : marked (prepared i .startHigh) := by
    refine ⟨.high,?_,by decide⟩
    change FinalAccent.Pitch.high ∈ lexPitch (revoice i.left .startHigh)
    rw [eq]
    simp
  rw [retained_iff i _ _ hb,and_iff_right h,eq,FinalAccent.pattern_iff]
  simp [Source,FinalAccent.score,frame,mute_eq]

private theorem convert_silence (bs : List Beat) :
    (silence bs).map toFinal = List.replicate bs.length .low := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change FinalAccent.Pitch.low :: (silence bs).map toFinal = _
    rw [ih,List.length_cons,List.replicate_succ]

private theorem converted (i : Input) :
    (score (info i).b .lexical).map toFinal = emit i .retained ∧
    (FurtherPitch.ordinary (info i).b).map toFinal = emit i .ordinary := by
  constructor
  · rw [score,List.map_append,convert_silence,emit,mute_eq]
    simp [lexPitch,convert,info,Member.all,FinalAccent.Member.all,List.map_map,
      TurnTone.slot,Function.comp_def]
  · rw [FurtherPitch.ordinary,List.map_append,convert_silence,emit,FinalAccent.score,mute_eq]
    simp [frame,convert,info,Member.all,FinalAccent.Member.all,toFinal]

/-- Both actual contours of the īṣad rule pass through the conversion
from the earlier pitch alphabet, including the branch declining retention. -/
theorem slight_options (i : Input) (l : Lex) (z : Tier) (hl : Source i l)
    (s : Slight (prepared i l)) (n : ¬∃ j, Special i j) :
    (∃ t, ((l,t),z) ∈ run i) ↔
      ∃ ps, FurtherPitch.slight ⟨info (prepared i l),ps⟩ = true ∧ z = ps.map toFinal := by
  let b := prepared i l
  have no : ¬ ∃ j, Special b j := by simpa only [b,grounds_stable] using n
  have valid (t : Result) : ResultOf b t ↔ t = .retained ∨ t = .ordinary := by
    rw [← results_iff,results,if_pos (List.isEmpty_iff.mpr
      (Classical.byContradiction fun k => no ((special_not_empty b).mp k)))]
    rw [background,if_pos ((slight_iff b).mpr s)]
    simp
  have localPitch (ps : List Pitch) :
      FurtherPitch.slight ⟨info b,ps⟩ = true ↔
        ps = score (info b).b .lexical ∨ ps = FurtherPitch.ordinary (info b).b := by
    have h := (FurtherPitch.exactSlight.iff_spec (seek b .lexical)).mp ((slight_iff b).mpr s)
    rw [FurtherPitch.exactSlight.iff_spec]
    exact (and_iff_right h.1).trans ((and_iff_right h.2.1).trans
      ((and_iff_right h.2.2.1).trans ((and_iff_right h.2.2.2.1).trans
        (or_congr (realizes_iff ..) (FurtherPitch.ordinary_iff _)))))
  have eq (t : Result) : ((l,t),z) ∈ run i ↔
      (t = .retained ∨ t = .ordinary) ∧ emit b t = z := by
    rw [exact_run]
    change (Source i l ∧ ResultOf b t ∧ Realized b z t) ↔ _
    rw [and_iff_right hl,valid,emit_iff]
  change _ ↔ ∃ ps, FurtherPitch.slight ⟨info b,ps⟩ = true ∧ z = ps.map toFinal
  simp only [eq,localPitch,or_and_right,exists_or,exists_eq_left,
    (converted b).1,(converted b).2,eq_comm]

section Examples

/- The named keys and relevant contrasts follow Certified.AccentDomains,
Certified.FurtherPitch and Certified.FinalAccent. The hypothetical outer
pair with veda demonstrates the two distinct derivational histories of
the same stem key. Changed features, simultaneous grounds and replacement
lexical tiers are controls, without claims of attestation. -/

private def word (k : String) (n : Nat) : Member := ⟨k,peak,List.replicate n dim⟩

private def tool : Input :=
  {left := ⟨"veda",dim,[dim]⟩, right := word "karṇa" 1, bahu := true,
   leftAffix := "ghañ", meaning := .instrument}

private def ac : Input := {tool with leftAffix := "ac", meaning := .other}

/-- Changing derivation changes the audible contour. Supplying the
independent mark reading on karṇa masks the same distinction. -/
theorem lexical_controls :
    run tool = [((.endHigh,.retained),[.low,.high,.low,.low])] ∧
    run ac = [((.startHigh,.retained),[.high,.low,.low,.low])] ∧
    run {tool with meaning := .other} = [((.given,.ordinary),[.low,.low,.low,.high])] ∧
    run {tool with leftSense := .livestockMark} =
      [((.endHigh,.placed 112),[.low,.low,.high,.low])] ∧
    run {ac with leftSense := .livestockMark} =
      [((.startHigh,.placed 112),[.low,.low,.high,.low])] := by decide

private def speaking : Input :=
  {left := word "pra" 0, right := word "lapitum" 2, root := "lap", gatiOf := some 7,
   verbId := 7, affix := some ⟨"tumun","tum",['n']⟩}

theorem gati_controls :
    run speaking = [((.given,.retained),[.high,.low,.low,.low])] ∧
    run {speaking with intervening := ["a"]} =
      [((.given,.placed 139),[.low,.high,.low,.low])] ∧
    run {speaking with affix := some ⟨"tumun","tum",[]⟩} =
      [((.given,.placed 139),[.low,.high,.low,.low])] ∧
    run {speaking with left := word "ā" 0, right := word "gantu" 1, root := "gam", affix := some ⟨"tun","tu",['n']⟩} =
      [((.given,.placed 139),[.low,.high,.low])] ∧
    run {speaking with verbId := 8} = [((.given,.ordinary),[.low,.low,.low,.high])] := by
  decide

private def employed : Input :=
  {left := word "pra" 0, right := word "yukta" 1, root := "yuj", gatiOf := some 0,
   role := .object, affix := some ⟨"kta","ta",['k']⟩, whole := "prayukta"}

theorem growth_controls :
    run employed = [((.given,.placed 147),[.low,.low,.high])] ∧
    run {employed with whole := ""} = [((.given,.retained),[.high,.low,.low])] ∧
    run {employed with whole := "", role := .agent} =
      [((.given,.placed 144),[.low,.low,.high])] ∧
    run {employed with affix := some ⟨"ktavatu","tavat",['k']⟩} =
      [((.given,.placed 139),[.low,.high,.low])] := by decide

private def faint : Input :=
  {left := ⟨"īṣad",dim,[peak]⟩, right := word "kaḍāra" 2, quality := true}

private def dish : Input :=
  {left := word "pātre" 1, right := word "samita" 2, whole := "pātresamita", censure := true}

theorem optional_and_class_controls :
    run faint = [((.given,.retained),[.low,.high,.low,.low,.low]),
                 ((.given,.ordinary),[.low,.low,.low,.low,.high])] ∧
    run {faint with affix := some ⟨"kta","ta",['k']⟩} =
      [((.given,.ordinary),[.low,.low,.low,.low,.high])] ∧
    run dish = [((.given,.placed 81),[.high,.low,.low,.low,.low])] ∧
    run {dish with censure := false} = [((.given,.ordinary),[.low,.low,.low,.low,.high])] := by
  decide

private def graded : Input :=
  {left := word "sarva" 1, right := word "pāñcālaka" 3, grades := [⟨7,3,12⟩]}

private def world : Input :=
  {left := word "viśva" 1, right := word "deva" 1, bahu := true, named := true}

private def belly : Input :=
  {left := word "vṛka" 1, right := word "udara" 2, bahu := true, named := true}

private def insult : Input :=
  {belly with left := word "kuṇḍa" 1, named := false, censure := true}

private def relation : Input :=
  {left := word "gārgī" 1, right := word "bandhu" 1, bahu := true, labels := ["nadī"]}

theorem grade_controls :
    run graded = [((.given,.placed 105),[.low,.high,.low,.low,.low,.low])] ∧
    run {graded with grades := [⟨7,3,32⟩]} =
      [((.given,.ordinary),[.low,.low,.low,.low,.low,.high])] ∧
    run world = [((.given,.placed 106),[.low,.high,.low,.low])] ∧
    run {world with named := false} = [((.given,.retained),[.high,.low,.low,.low])] := by
  decide

theorem sense_controls :
    run belly = [((.given,.placed 107),[.low,.high,.low,.low,.low])] ∧
    run insult = [((.given,.placed 108),[.low,.high,.low,.low,.low])] ∧
    run {belly with censure := true} =
      [((.given,.placed 107),[.low,.high,.low,.low,.low]),
       ((.given,.placed 108),[.low,.high,.low,.low,.low])] ∧
    run relation = [((.given,.placed 109),[.low,.high,.low,.low])] ∧
    run {relation with labels := []} = [((.given,.retained),[.high,.low,.low,.low])] := by
  decide

private def waterless : Input :=
  {left := word "nir" 0, right := word "udaka" 2, whole := "nirudaka", bahu := true}

private def privative : Input :=
  {left := word "niṣ" 0, right := word "kālaka" 2, whole := "niṣkālaka",
   dryList := [⟨"niṣkālaka","control"⟩]}

theorem dry_controls :
    run waterless = [((.given,.placed 184),[.low,.low,.low,.high])] ∧
    run {waterless with whole := ""} = [((.given,.retained),[.high,.low,.low,.low])] ∧
    run privative = [((.given,.ordinary),[.low,.low,.low,.high])] ∧
    run {privative with formation := some ("kāla","kan")} =
      [((.given,.placed 184),[.low,.low,.low,.high])] := by decide

end Examples
end Panini.Whole.CompoundTonePass
