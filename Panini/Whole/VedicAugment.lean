import Panini.Whole.SpecialVoice
import Panini.Whole.FutureTime
import Panini.Certified.VerbAlternation
import Panini.Certified.RepeatedBase
import Panini.Certified.WordEndings
import Panini.Certified.ConsonantChoice

/-!
# Does the second singular future distinguish vṛt from vṛdh?

Use the ordinary 7.2.59–60 branch of this assignment. Take unprefixed
bhvādi vṛtu, vṛdhu and kṛpū in ability, one addressee and the agentive
reading of SpecialVoice. All its temporal assumptions and exclusions
apply, including its mixed-day reading. No conditional, san, Vedic
perfect, homonyms, alternative sense, accent, optional doubling or
external contact. The word is isolated. The lexical and temporal
analyses are supplied. Neither the suffix, voice nor iṭ is input.

SpecialVoice stops at the insertion and the ending. VoiceRestrictions
projects the future to a suffix onset and carries san through grade.
FutureTime has ā-gam and no middle. Here the two contacts of a single
future word matter. The received ending both determines the scope of
the prohibition and deletes the s of tās. At the other edge iṭ exposes
ṣatva and protects the dh of vṛdh. Without it vṛt and vṛdh converge.

Kāśikā and Nyāsa give the two vartsyati examples, the contrast with
vartiṣyate, and the loss of aspiration before s. They distinguish the
scope of the two rules before tās. For kṛp follow the explicit middle
options of Bālamanoramā. Its kalpitāse and kalptāse are cited second
singular forms. The other second singular forms below are predictions.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.59.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.60.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.93.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.44.htm
Kāśikā on guṇa, tās before si/se, kṛp, affix ṣ and khari ca
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.50.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.18.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.59.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.55.htm
-/

namespace Panini.Whole.VedicAugment
open Batch Certified Derivation Grammar
open B018 (Pada)
open FutureActions (Clock Future)
open SpecialVoice (Route Result Dated InDay)

inductive Root where
  | turn | grow | able
  deriving DecidableEq

def entry : Root → SpecialVoice.Entry
  | .turn => .vrt
  | .grow => .vrdh
  | .able => .krp

def request (r : Root) (c : Clock) : SpecialVoice.Request := ⟨entry r,c,1⟩
def stage (r : Root) (c : Clock) := SpecialVoice.machine.outputs (request r c)
def cell (r : Root) (t : Route) (p : Pada) :=
  SpecialVoice.realize ⟨entry r,.eka,t⟩ p

def Voice (r : Root) (t : Route) (p : Pada) :=
  p = .atmane ∨ r = .able ∨ t = .simple

theorem stage_iff (r : Root) (c : Clock) (z : Result) :
    z ∈ stage r c ↔ ∃ t p, Dated c t ∧ Voice r t p ∧ z = cell r t p := by
  rw [stage,SpecialVoice.complete]
  have v (t : Route) (p : Pada) :
      SpecialVoice.Voice ⟨entry r,.eka,t⟩ p ↔ Voice r t p := by
    cases r <;> simp [SpecialVoice.Voice,SpecialVoice.Extra,Voice,entry]
  constructor
  · rintro ⟨t,n,h,a,b⟩
    have hn : n = .eka := by
      have unit : Personal.CountFits 1 n := a
      cases n <;> simp [Personal.CountFits] at unit ⊢
    subst n
    obtain ⟨g,u⟩ := (SpecialVoice.reading_iff ..).mp b
    exact ⟨t,z.voice,h,(v ..).mp g,u⟩
  · rintro ⟨t,p,h,g,rfl⟩
    exact ⟨t,.eka,h,rfl,(SpecialVoice.reading_iff ..).mpr ⟨(v ..).mpr g,rfl⟩⟩

/-! Use the entire deleted marker record of the same root that
licensed taṅ. kxp is the lexical key of AugmentChoices, irrespective
of the spelling kṛp that still goes to guṇa. -/

def marks (r : Root) : List Char :=
  (Markers.deleted (SpecialVoice.log (entry r))).filterMap fun
    | .v .uu _ _ => some 'U'
    | .v .u _ _ => some 'u'
    | _ => none

def key : Root → String
  | .turn => "vft" | .grow => "vfD" | .able => "kxp"

def classSite (z : Result) : Absolutives.Designation :=
  {basis := .dhatoh, personal := none, out := [.ardhadhatuka]
   markers := if z.inserted = .tasi then ['i'] else []}

def proposal (r : Root) (z : Result) (i : Bool) : AugmentChoices.Query :=
  let tas := z.inserted == .tasi
  let head := if tas then 't' else 's'
  let tail := if tas then ['A','s'] else ['y','a']
  {root := key r, gana := 1, markers := marks r
   category := if Absolutives.assigns (classSite z) .ardhadhatuka then .ardha else .other
   onset := head, tail, affix := if tas then .tas else .sya
   pada := if z.voice = .atmane then .atma else .para
   out := if i then 'i' :: head :: tail else head :: tail}

def veto (r : Root) (z : Result) :=
  let q := proposal r z false
  AugmentChoices.fourSRun q || AugmentChoices.klpRun q

def regular (r : Root) (z : Result) (i : Bool) :=
  let q := proposal r z i
  AugmentChoices.svaratiRun q || AugmentChoices.defaultRun q

def choices (r : Root) (z : Result) :=
  if veto r z then [false] else [false,true].filter (regular r z)

theorem class_eq (z : Result) :
    Absolutives.assigns (classSite z) .ardhadhatuka = true := by
  apply (Absolutives.exactRemainder.iff_spec _).mpr
  by_cases h : z.inserted = .tasi <;>
    simp [Absolutives.RemainderSpec,classSite,h]

theorem marker_eq (r : Root) : marks r = if r = .able then ['U'] else ['u'] := by
  cases r <;> rfl

open AugmentChoices (Site SSite Bare Short) in
theorem boundary (r : Root) (t : Route) (p : Pada) (i : Bool) :
    let q := proposal r (cell r t p) i
    Site q ∧ (SSite q ↔ t = .simple) ∧ (Bare q ↔ i = false) ∧
      (Short q ↔ i = true) := by
  have s : AugmentChoices.Val 's' := by unfold AugmentChoices.Val; decide
  have a : AugmentChoices.Val 't' := by unfold AugmentChoices.Val; decide
  cases t <;> cases i <;>
    simp [SSite,Site,Bare,Short,proposal,class_eq,cell,SpecialVoice.realize,
      SpecialVoice.sign,a,s]

-- connects: Panini.Certified.Absolutives | Panini.Certified.AugmentChoices | veto_iff | Among these classified future signs only kṛp carries the prohibition beyond sya into tās.
theorem veto_iff (r : Root) (t : Route) (p : Pada) :
    veto r (cell r t p) = true ↔ p = .parasmai ∧ (t = .simple ∨ r = .able) := by
  obtain ⟨a,b,d,_⟩ := boundary r t p false
  simp only [veto,Bool.or_eq_true,AugmentChoices.exactFourS.iff_spec,
    AugmentChoices.exactKlp.iff_spec,AugmentChoices.FourS,AugmentChoices.Klp,a,b,d]
  cases r <;> cases t <;> cases p <;>
    simp [proposal,cell,SpecialVoice.realize,SpecialVoice.sign,key]

-- connects: Panini.Whole.SpecialVoice | Panini.Certified.AugmentChoices | ordinary_iff | Recover the ūdit alternative from the parsed teaching form, separately from the same-word prohibition.
theorem ordinary_iff (r : Root) (t : Route) (p : Pada) (i : Bool) :
    regular r (cell r t p) i = true ↔ r = .able ∨ i = true := by
  obtain ⟨a,_,b,d⟩ := boundary r t p i
  simp only [regular,Bool.or_eq_true,AugmentChoices.exactSvarati.iff_spec,
    AugmentChoices.exactDefault.iff_spec,AugmentChoices.Svarati,AugmentChoices.DefaultIt,a,b,d]
  cases r <;> cases i <;> simp [proposal,marker_eq,key]

def Permitted (r : Root) (p : Pada) (i : Bool) : Prop :=
  match p with
  | .atmane => i = true ∨ r = Root.able
  | .parasmai => i = false

theorem priority (r : Root) (t : Route) (p : Pada) (h : Voice r t p) (i : Bool) :
    i ∈ choices r (cell r t p) ↔ Permitted r p i := by
  simp only [choices,veto_iff]
  cases p with
  | atmane => cases i <;> simp [ordinary_iff,Permitted]
  | parasmai =>
    have ok : t = .simple ∨ r = .able := by
      simpa [Voice,or_comm] using h
    simp [ok,Permitted]

/-! The actual suffix material is handed on twice. Give the root its
light penultimate grade, and test the opposite edge for s loss. -/

abbrev Text := List Char
def phones (xs : Text) : B126.Form :=
  (xs.filterMap Phonemes.readChar?).map Phonemes.to126

def initial : Root → Char
  | .able => 'k' | _ => 'v'
def finalStop : Root → Char
  | .turn => 't' | .grow => 'D' | .able => 'p'

theorem lexicon (r : Root) :
    Phonemes.slpToIAST? (String.mk [initial r,'f',finalStop r]) =
      some (SpecialVoice.base (entry r)) := by
  cases r <;> rfl

def gradeSite (r : Root) (xs : Text) : VerbAlternation.Site :=
  {left := [initial r],trial := 'f',right := [finalStop r]
   a := {cls := .ardha,text := xs}
   out := initial r :: B175.guna 'f' ++ [finalStop r]}

def grade (r : Root) (xs : Text) :=
  if VerbAlternation.internalRun (gradeSite r xs) then (gradeSite r xs).out
  else [initial r,'f',finalStop r]

theorem grade_eq (r : Root) (xs : Text) :
    grade r xs = [initial r,'a','r',finalStop r] := by
  have g : VerbAlternation.Internal (gradeSite r xs) := by
    refine ⟨⟨.inr rfl,by simp [gradeSite]⟩,
      .inl ⟨.inr (.inr (.inl rfl)),finalStop r,?_,rfl⟩,
      ['a','r'],.inr (.inr (.inl ⟨.inl rfl,rfl⟩)),rfl⟩
    cases r <;> decide
  rw [grade,if_pos ((VerbAlternation.exactInternal.iff_spec _).mpr g)]
  rfl

def liquid (r : Root) (xs : Text) : WordEndings.Liquid :=
  {key := SpecialVoice.base (entry r)
   left := phones (xs.take 2), focus := ((phones xs)[2]?).getD (.p .a)
   right := phones (xs.drop 3), out := phones (xs.set 2 'l')}

def base (r : Root) (xs : Text) : Text :=
  let g := grade r xs
  if WordEndings.krp (liquid r g) then g.set 2 'l' else g

def strong : Root → Text
  | .turn => ['v','a','r','t']
  | .grow => ['v','a','r','D']
  | .able => ['k','a','l','p']

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.WordEndings | base_eq | The r exposed by grading the penultimate ṛ becomes l in the kṛp entry alone.
theorem base_eq (r : Root) (xs : Text) : base r xs = strong r := by
  have k : WordEndings.krp (liquid r (grade r xs)) = true ↔ r = .able := by
    rw [WordEndings.exactKrp.iff_spec,grade_eq]
    cases r with
    | turn => exact iff_of_false (fun h => (by decide : "vṛt" ≠ "kṛp") h.2.1) (by decide)
    | grow => exact iff_of_false (fun h => (by decide : "vṛdh" ≠ "kṛp") h.2.1) (by decide)
    | able => exact iff_of_true ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩ rfl
  simp only [base,k,grade_eq]
  cases r <;> rfl

def splice (z : Result) (xs : Text) : RepeatedBase.Junction :=
  {stem := phones xs, right := phones z.ending.toList
   origin := if z.inserted = .tasi then .tasi else .other
   out := phones (xs.dropLast ++ z.ending.toList)}

def clipped (z : Result) (xs : Text) :=
  if RepeatedBase.omitS .s (splice z xs) then xs.dropLast else xs

def signText (t : Route) (i : Bool) : Text :=
  (if i then ['i'] else []) ++
    (match t with | .simple => ['s','y','a'] | .periphrastic => ['t','A'])

theorem omit_iff (r : Root) (t : Route) (p : Pada) (i : Bool) :
    let z := cell r t p
    RepeatedBase.omitS .s (splice z (proposal r z i).out) = true ↔
      t = .periphrastic := by
  dsimp only
  rw [RepeatedBase.exactOmitS.iff_spec]
  cases t with
  | simple =>
    refine iff_of_false (fun h => ?_) (by decide)
    have e : (splice (cell r .simple p) (proposal r (cell r .simple p) i).out).origin =
        .other := rfl
    have u := h.1
    simp [RepeatedBase.FutureOrBe,e] at u
  | periphrastic =>
    refine iff_of_true ⟨.inl rfl,?_,.inr rfl,?_⟩ rfl
    · cases p <;> exact ⟨_,rfl⟩
    · refine ⟨phones (signText .periphrastic i),?_,?_⟩
      · cases i <;> rfl
      · cases i <;> cases p <;> rfl

-- connects: Panini.Whole.SpecialVoice | Panini.Certified.RepeatedBase | clipped_eq | Both second singular endings remove the final s of the chosen tās, preserving any iṭ at its left.
theorem clipped_eq (r : Root) (t : Route) (p : Pada) (i : Bool) :
    clipped (cell r t p) (proposal r (cell r t p) i).out = signText t i := by
  simp only [clipped,omit_iff]
  cases t <;> cases i <;> rfl

def right (xs : Text) :=
  if SibilantLimits.suffixS (FutureTime.retro xs) then xs.set 1 'z' else xs

def medial : Route → Bool → Text
  | .simple,false => ['s','y','a']
  | .simple,true => ['i','z','y','a']
  | .periphrastic,i => (if i then ['i'] else []) ++ ['t','A']

theorem retro_iff (t : Route) (i : Bool) :
    SibilantLimits.suffixS (FutureTime.retro (signText t i)) = true ↔
      t = .simple ∧ i = true := by
  rw [SibilantLimits.exactSuffixS.iff_spec]
  cases t <;> cases i
  · exact iff_of_false (fun h => nomatch h.1.2.2) (by decide)
  · exact iff_of_true ((SibilantLimits.exactSuffixS.iff_spec _).mp rfl) ⟨rfl,rfl⟩
  · exact iff_of_false (fun h => nomatch h.1.2.2) (by decide)
  · exact iff_of_false (fun h => nomatch h.1.2.2) (by decide)

def ending : Pada → Text
  | .atmane => ['s','e'] | .parasmai => ['s','i']

def rest (z : Result) (xs : Text) :=
  right (clipped z xs) ++ z.ending.toList

-- connects: Panini.Certified.RepeatedBase | Panini.Certified.SibilantLimits | rest_eq | At one edge tAs loses s before the second-person ending. Only a surviving isya has a suffix s in the scope of i.
theorem rest_eq (r : Root) (t : Route) (p : Pada) (i : Bool) :
    rest (cell r t p) (proposal r (cell r t p) i).out = medial t i ++ ending p := by
  simp only [rest,clipped_eq,right,retro_iff]
  cases p <;> cases t <;> cases i <;> rfl

def contact (xs ys : Text) : ConsonantChoice.Contact :=
  {x := ((phones xs).getLast?.map B126.Phone.radical).getD .a
   right := (phones ys).map B126.Phone.radical, padaEnd := false, out := .t}

def left (xs ys : Text) :=
  if ConsonantChoice.hardContact (contact xs ys) then xs.dropLast ++ ['t'] else xs

theorem dental_iff (r : Root) (t : Route) (p : Pada) (i : Bool) :
    ConsonantChoice.hardContact (contact (strong r) (medial t i ++ ending p)) = true ↔
      i = false ∧ r ≠ .able := by
  rw [ConsonantChoice.exactHard.iff_spec]
  have head : (contact (strong r) (medial t i ++ ending p)).right =
      (if i then Sound.i else if t = .simple then Sound.s else Sound.t) ::
        (contact (strong r) (medial t i ++ ending p)).right.tail := by
    cases i <;> cases t <;> rfl
  have tooth :
      ConsonantChoice.Car (contact (strong r) (medial t i ++ ending p)).x .t ↔
        r ≠ .able := by
    rw [← ConsonantChoice.car_iff]
    cases r with
    | turn | grow => exact iff_of_true rfl (by decide)
    | able => exact iff_of_false (by exact fun h => nomatch h) (by decide)
  unfold ConsonantChoice.HardContactSpec
  rw [head]
  simp only [show (contact (strong r) (medial t i ++ ending p)).out = .t from rfl,tooth]
  cases t <;> cases i <;> simp

def audible (r : Root) (i : Bool) : Text :=
  if r = .grow ∧ i = false then ['v','a','r','t'] else strong r

def spell (r : Root) (z : Result) (i : Bool) :=
  let xs := (proposal r z i).out
  let ys := rest z xs
  String.mk (left (base r xs) ys ++ ys)

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.ConsonantChoice | spell_eq | Preserve the strengthened stem and its complete suffix. Only direct khar contact converts the root-final dh to t.
theorem spell_eq (r : Root) (t : Route) (p : Pada) (i : Bool) :
    spell r (cell r t p) i = String.mk (audible r i ++ (medial t i ++ ending p)) := by
  simp only [spell,rest_eq,base_eq,left,dental_iff]
  cases i <;> cases r <;> rfl

def prediction (r : Root) (t : Route) (p : Pada) (i : Bool) :=
  (match r with
    | .turn => "vart"
    | .grow => if i then "vardh" else "vart"
    | .able => "kalp") ++
  (match t with
    | .simple => if i then "iṣya" else "sya"
    | .periphrastic => if i then "itā" else "tā") ++
  (if p = .atmane then "se" else "si")

theorem visible (r : Root) (t : Route) (p : Pada) (i : Bool) :
    Phonemes.slpToIAST? (spell r (cell r t p) i) = some (prediction r t p i) := by
  rw [spell_eq]
  cases i <;> cases r <;> cases t <;> cases p <;> rfl

def finish (r : Root) (z : Result) :=
  (choices r z).filterMap fun i =>
    (Phonemes.slpToIAST? (spell r z i)).map fun w => ((z,i),w)

theorem finish_iff (r : Root) (t : Route) (p : Pada) (h : Voice r t p)
    (z : Result) (i : Bool) (w : String) :
    ((z,i),w) ∈ finish r (cell r t p) ↔
      z = cell r t p ∧ Permitted r p i ∧ w = prediction r t p i := by
  simp only [finish,List.mem_filterMap,visible,Option.map_some,Option.some.injEq,
    Prod.mk.injEq,priority r t p h]
  constructor
  · rintro ⟨_,a,⟨rfl,rfl⟩,rfl⟩
    exact ⟨rfl,a,rfl⟩
  · rintro ⟨rfl,a,rfl⟩
    refine ⟨i,a,?_⟩
    first | rfl | exact ⟨rfl,rfl⟩ | exact ⟨⟨rfl,rfl⟩,rfl⟩

def trace (r : Root) (c : Clock) (u : Result × Bool) (w : String) :=
  ∃ t p, Dated c t ∧ Voice r t p ∧ u.1 = cell r t p ∧
    Permitted r p u.2 ∧ w = prediction r t p u.2

def run (r : Root) (c : Clock) := (stage r c).flatMap (finish r)

-- connects: Panini.Whole.SpecialVoice | Panini.Certified.AugmentChoices | trace_iff | Every actual future sign and licensed second singular ending feeds its own selection of iṭ through to the word.
theorem trace_iff (r : Root) (c : Clock) (u : Result × Bool) (w : String) :
    (u,w) ∈ run r c ↔ trace r c u w := by
  rcases u with ⟨z,i⟩
  rw [run,List.mem_flatMap]
  constructor
  · rintro ⟨y,a,b⟩
    obtain ⟨t,p,d,h,rfl⟩ := (stage_iff ..).mp a
    exact ⟨t,p,d,h,(finish_iff r t p h ..).mp b⟩
  · rintro ⟨t,p,d,h,a⟩
    exact ⟨_,(stage_iff ..).mpr ⟨t,p,d,h,rfl⟩,(finish_iff r t p h ..).mpr a⟩

theorem dated (c : Clock) (h : Future c) : ∃ t, Dated c t := by
  by_cases a : InDay c
  · exact ⟨.simple,h,a⟩
  · exact ⟨.periphrastic,h,a⟩

def grammar (r : Root) : Pass Clock (Result × Bool) String where
  accepts := Future
  allows := trace r
  run := run r
  checked := trace_iff r
  progress c := by
    constructor
    · intro h
      obtain ⟨t,a⟩ := dated c h
      exact ⟨(cell r t .atmane,true),_,t,.atmane,a,.inl rfl,rfl,.inl rfl,rfl⟩
    · rintro ⟨_,_,_,_,h,_⟩
      exact h.1

def Reading (r : Root) (c : Clock) (w : String) :=
  ∃ t p i, Dated c t ∧ Voice r t p ∧ Permitted r p i ∧ w = prediction r t p i

-- connects: Panini.Whole.SpecialVoice | Panini.Certified.ConsonantChoice | sound_complete | Starting with a lexical entry and a range of times, characterize all second singular words including the dental alternation.
theorem sound_complete (r : Root) (c : Clock) (w : String) :
    w ∈ (grammar r).outputs c ↔ Reading r c w := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨_,i⟩,t,p,d,h,_,b,e⟩
    exact ⟨t,p,i,d,h,b,e⟩
  · rintro ⟨t,p,i,d,h,b,e⟩
    exact ⟨(cell r t p,i),t,p,d,h,rfl,b,e⟩

theorem progress (r : Root) (c : Clock) :
    (grammar r).run c ≠ [] ↔ Future c := ((grammar r).productive c).symm

theorem witness (r : Root) (c : Clock) (t : Route) (h : Dated c t) :
    prediction r t .atmane true ∈ (grammar r).outputs c :=
  (sound_complete ..).mpr ⟨t,.atmane,true,h,.inl rfl,.inl rfl,rfl⟩

theorem continues (r : Root) (c : Clock) (z : Result) (h : z ∈ stage r c)
    (i : Bool) (a : i ∈ choices r z) :
    ∃ w, ((z,i),w) ∈ (grammar r).run c := by
  obtain ⟨t,p,d,v,rfl⟩ := (stage_iff ..).mp h
  exact ⟨_,(trace_iff ..).mpr ⟨t,p,d,v,rfl,(priority r t p v i).mp a,rfl⟩⟩

theorem seats (r : Root) (c : Clock) (t : Route) (h : Dated c t) :
    stage r c = cell r t .atmane ::
      (if r = .able ∨ t = .simple then [cell r t .parasmai] else []) := by
  have chosen : SpecialVoice.pick (request r c) = some t :=
    (SpecialVoice.date_iff ..).mpr h
  have a : RootFormation.future (SpecialVoice.input (entry r) t) =
      [SpecialVoice.expected (entry r) t] := by
    cases t <;> simp only [SpecialVoice.input,SpecialVoice.residue] <;> rfl
  have first : SpecialVoice.selection.outputs (request r c) = [⟨entry r,.eka,t⟩] := by
    have count : Personal.number (request r c).count = some .eka := rfl
    have d : (request r c).root = entry r := rfl
    simp [Pass.outputs,SpecialVoice.selection,SpecialVoice.prepare,chosen,count,d,a,
      SpecialVoice.read_expected]
  rw [stage,SpecialVoice.machine,Pass.outputs_chain,first,List.flatMap_singleton]
  cases r <;> cases t <;> rfl

/-- The only unbounded traversal is over the finite input time list.
One date and one number give at most two voices. Only the middle can
yield two words. The remaining operations inspect finite sound lists. -/
theorem bounded (r : Root) (c : Clock) : ((grammar r).run c).length ≤ 3 := by
  by_cases h : Future c
  · obtain ⟨t,d⟩ := dated c h
    change (run r c).length ≤ 3
    rw [run,seats r c t d,List.flatMap_cons,List.length_append]
    have mid : (finish r (cell r t .atmane)).length ≤ 2 := by
      unfold finish
      refine Nat.le_trans (List.length_filterMap_le ..) ?_
      unfold choices
      split
      · decide
      · exact List.length_filter_le ..
    have more : (finish r (cell r t .parasmai)).length ≤ 1 ∨
        ¬(r = .able ∨ t = .simple) := by
      by_cases g : r = .able ∨ t = .simple
      · left
        unfold finish
        refine Nat.le_trans (List.length_filterMap_le ..) ?_
        have b := (veto_iff r t .parasmai).mpr ⟨rfl,g.symm⟩
        simp [choices,b]
      · exact .inr g
    split
    · rename_i b
      rw [List.flatMap_singleton]
      exact Nat.add_le_add mid (more.resolve_right (fun n => n b))
    · simp
      omega
  · have nil : (grammar r).run c = [] := by
      exact Classical.byContradiction fun a => h ((progress r c).mp a)
    simp [nil]

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.ConsonantChoice | coincidence | The common word requires a future onset within today, allowing the active sign without iṭ and hence dh to t.
theorem coincidence (c : Clock) (w : String) :
    w ∈ (grammar .turn).outputs c ∧ w ∈ (grammar .grow).outputs c ↔
      Dated c .simple ∧ w = "vartsyasi" := by
  rw [sound_complete,sound_complete]
  constructor
  · rintro ⟨⟨t,p,i,d,a,b,rfl⟩,⟨u,q,j,e,g,k,m⟩⟩
    have dt := (SpecialVoice.date_iff (request .turn c) t).mpr d
    have du := (SpecialVoice.date_iff (request .turn c) u).mpr e
    have eq := Option.some.inj (dt.symm.trans du)
    subst u
    cases p <;> cases q <;> simp [Permitted] at b k <;> subst i <;> subst j <;>
      cases t <;> simp [prediction,Voice] at m a g ⊢
    exact d
  · rintro ⟨d,rfl⟩
    exact ⟨⟨.simple,.parasmai,false,d,.inr (.inr rfl),rfl,rfl⟩,
      ⟨.simple,.parasmai,false,d,.inr (.inr rfl),rfl,rfl⟩⟩

open SpecialVoice (mixed later) in
theorem examples :
    (grammar .turn).outputs mixed = ["vartiṣyase","vartsyasi"] ∧
    (grammar .grow).outputs mixed = ["vardhiṣyase","vartsyasi"] ∧
    (grammar .able).outputs later = ["kalptāse","kalpitāse","kalptāsi"] ∧
    (grammar .able).outputs mixed = ["kalpsyase","kalpiṣyase","kalpsyasi"] :=
  ⟨rfl,rfl,rfl,rfl⟩

open SpecialVoice (mixed later) in
theorem controls :
    "vardhsyasi" ∉ (grammar .grow).outputs mixed ∧
    "kalpitāsi" ∉ (grammar .able).outputs later ∧
    "kalptāsse" ∉ (grammar .able).outputs later ∧
    (grammar .grow).outputs later = ["vardhitāse"] ∧
    (grammar .turn).outputs {mixed with more := [⟨10,some 0⟩]} = [] := by
  rw [examples.2.1,examples.2.2.1]
  exact ⟨by decide,by decide,by decide,rfl,rfl⟩

end Panini.Whole.VedicAugment
