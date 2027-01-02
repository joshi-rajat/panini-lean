import Panini.Whole.Visibility
import Panini.Certified.Consonants
import Panini.Certified.FinalAlternations

/-!
# From dental contact through optional doubling to a visible loss site

One internal window of connected speech. Inspect the first two sounds
after a vowel or postvocalic r/h for the contacts before ṣ and after ś.
Then inspect the first of these sounds for doubling, retaining **all**
grounds for a required singleton. Inspect the first triple of the resulting
stretch (including r/h when present) for optional loss. The trace retains
copying even when loss subsequently restores the single sound.

This is a projection to those sites. All other contacts are taken as
already settled or inert between steps. In particular no change at
45 or 53–63 of the focused consonants, no further site scan, and no
iteration are claimed. The sound tier uses table representatives.
The caller supplies the immediately preceding nucleus, lexical analysis
before fusion, and the remaining connected sounds. The examples include
formal sound windows in addition to lexical illustrations.

The vowel pass follows one nucleus from the pause option through
dependent pitch to pronunciation. In the joined pass the remaining
stretch must end in the proposed vowel, preceded solely by consonants.
The supplied analysis of that vowel carries its nasal flag, quantity
and lexical pitch.

Use the Kāśikā readings documented in Certified.Consonants at 40–44,
46–52 and 64–68, including the Kaumudī pairing for yam. For 57 use
Certified.FinalAlternations, including long vowels and the pragṛhya bar.
Compare the direct stop case in Whole.CopyStop and the later substitution
feeding 65 in Whole.LastContact.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
-/

namespace Panini.Whole.FinalWindow
open Batch Certified Consonants
open B200 (Nucleus Doubling Aperture School)

structure Front where
  first : Sound
  rest : List Sound
  deriving DecidableEq

inductive Side where
  | beforeSsa | afterSha
  deriving DecidableEq

def Side.trigger : Side → Sound
  | .beforeSsa => .«ṣ» | .afterSha => .«ś»

def Side.order : Side → Sound → List Sound → Front
  | .beforeSsa,x,xs => ⟨x,.«ṣ» :: xs⟩
  | .afterSha,x,xs => ⟨.«ś»,x :: xs⟩

def inspect : Front → Option (Side × Sound × List Sound)
  | ⟨.«ś»,z :: ys⟩ => some (.afterSha,z,ys)
  | ⟨x,.«ṣ» :: ys⟩ => some (.beforeSsa,x,ys)
  | _ => none

def test (s : Side) (x z : Sound) : Contact :=
  ⟨x,s.trigger,s == .afterSha,.internal,false,z⟩

def barred (s : Side) (x : Sound) :=
  match s with
  | .beforeSsa => keepContact blocks43 (test s x x)
  | .afterSha => keepContact blocks44 (test s x x)

def assimilate (s : Side) (x : Sound) :=
  match s with
  | .beforeSsa => runRetro (test s x s.trigger)
  | .afterSha => runPal (test s x s.trigger)

def dental := [Sound.t,.th,.d,.dh,.n]

theorem barred_iff (s : Side) (x : Sound) : barred s x = true ↔ x ∈ dental := by
  cases s <;>
    simp [barred,exactBeforeSsa.iff_spec,exactAfterSha.iff_spec,retained,
      test,Side.trigger,veto43,veto44,dental]

theorem assimilate_iff (s : Side) (x : Sound) : assimilate s x = true ↔ x = .s := by
  cases s <;>
    simp [assimilate,exactPalatal.iff_spec,exactRetroflex.iff_spec,palSpec,retroSpec,
      test,Side.trigger,veto42,veto43,veto44,matchesRow,List.zip] <;>
    rintro rfl <;> decide

/-- Distinguish a protected dental from a sound to which neither
contact applies. The distinction persists in the derivation trace. -/
def contact (p : Front) : Bool × Front :=
  match inspect p with
  | none => (false,p)
  | some (s,x,xs) =>
    if barred s x then (true,p)
    else if assimilate s x then (false,s.order s.trigger xs)
    else (false,p)

def AtContact (p : Front) (held : Bool) (r : Front) :=
  match inspect p with
  | none => held = false ∧ r = p
  | some (s,x,xs) =>
    (held = true ↔ x ∈ dental) ∧
    ((x = Sound.s ∧ r = s.order s.trigger xs) ∨ (x ≠ Sound.s ∧ r = p))

theorem contact_iff (p : Front) (b : Bool) (r : Front) :
    contact p = (b,r) ↔ AtContact p b r := by
  unfold contact AtContact
  cases inspect p with
  | none => simp [eq_comm]
  | some a =>
    rcases a with ⟨s,x,xs⟩
    by_cases e : x = .s
    · subst x
      simp [barred_iff,assimilate_iff,dental,eq_comm (b := r),eq_comm (b := b)]
    · by_cases t : x ∈ dental <;> cases b <;>
        simp [barred_iff,assimilate_iff,e,t,eq_comm (b := r)]

inductive Lead where | direct | r | h
  deriving DecidableEq

def Lead.sounds : Lead → List Sound
  | .direct => [] | .r => [.r] | .h => [.h]

structure Window where
  vowel : Nucleus
  lead : Lead := .direct
  input : Front
  teacher : Doubling := .unrestricted
  lemma : Lexeme := .other
  following : Lexeme := .other
  use : Speech := .description

def site (w : Window) (p : Front) : CopySite :=
  {left := (w.lead.sounds ++ [w.vowel.base]).map some,
   sound := p.first,right := p.rest.map some,quantity := w.vowel.quantity,
   teacher := w.teacher,lemma := w.lemma,following := w.following,use := w.use,
   replacement := [(p.first,false)]}

def signal (w : Window) (p : Front) (b : Ban) := keepOne b (site w p)

theorem signal_iff (w : Window) (p : Front) (b : Ban) :
    signal w p b = true ↔ Block b (site w p) := by
  have h : (site w p).replacement = [(site w p).token] := rfl
  unfold signal
  cases b
  · rw [exactPutra.iff_spec,Single,and_iff_left h]
  · rw [exactSar.iff_spec,Single,and_iff_left h]
  · rw [exactThree.iff_spec,Single,and_iff_left h]
  · rw [exactSakalya.iff_spec,Single,and_iff_left h]
  · rw [exactLong.iff_spec,Single,and_iff_left h]

def duplicate (q : CopySite) := {q with replacement := [q.token,q.token]}

def eligible (q : CopySite) :=
  offer rhSite (duplicate q) || offer directSite (duplicate q)

def Free (q : CopySite) := (RH q ∨ Direct q) ∧ ∀ b, ¬ Block b q

theorem eligible_iff (q : CopySite) : eligible q = true ↔ Free q := by
  have b (k : Ban) : Block k (duplicate q) ↔ Block k q := by cases k <;> rfl
  have two : (duplicate q).replacement = [(duplicate q).token,(duplicate q).token] := rfl
  simp only [eligible,Bool.or_eq_true,exactAfterRH.iff_spec,exactBeforeNonvowel.iff_spec,
    Double,b,two,or_true,and_true,Free,or_and_right]
  rfl

def copies (w : Window) (p : Front) :=
  if bans.any (signal w p) then [false]
  else if eligible (site w p) then [false,true] else [false]

theorem copies_iff (w : Window) (p : Front) (b : Bool) :
    b ∈ copies w p ↔ b = false ∨ Free (site w p) := by
  have hold : bans.any (signal w p) = true ↔ ∃ k, Block k (site w p) := by
    have all (k : Ban) : k ∈ bans := by cases k <;> decide
    simp [List.any_eq_true,signal_iff,all]
  by_cases h : Free (site w p)
  · have none : ¬ ∃ k, Block k (site w p) := fun ⟨k,a⟩ => h.2 k a
    cases b <;> simp [copies,hold,none,eligible_iff,h]
  · simp [copies,eligible_iff,h]

/-! The copy becomes an additional segment before the loss rules.
The earlier dental contacts must continue to read the original pair. -/
def raw (w : Window) (p : Front) (b : Bool) :=
  w.lead.sounds ++ (p.first :: (if b then p.first :: p.rest else p.rest))

def source : Lead → ConsonantChoice.PlaceInText
  | .direct => ⟨3961,by decide⟩
  | .r | .h => ⟨3960,by decide⟩

def early : Visibility.Client := {observer := ⟨3958,by decide⟩}
def late : Visibility.Client := {observer := ⟨3978,by decide⟩}
def later : Visibility.Client := {observer := ⟨3979,by decide⟩}

theorem addresses :
    Catalog.atOrdinal early.observer.val = ⟨8,4,44⟩ ∧
    Catalog.atOrdinal (source .r).val = ⟨8,4,46⟩ ∧
    Catalog.atOrdinal (source .direct).val = ⟨8,4,47⟩ ∧
    Catalog.atOrdinal late.observer.val = ⟨8,4,64⟩ ∧
    Catalog.atOrdinal later.observer.val = ⟨8,4,65⟩ := by decide +kernel

def edit (w : Window) (p : Front) (b : Bool) : Visibility.Edit :=
  ⟨source w.lead,raw w p false,raw w p b,[]⟩

theorem visibility (w : Window) (p : Front) (b : Bool) :
    Visibility.read (edit w p b) early = (.old,raw w p false) ∧
    Visibility.read (edit w p b) late = (.new,raw w p b) ∧
    Visibility.read (edit w p b) later = (.new,raw w p b) := by
  refine ⟨Visibility.before _ _ ?_,Visibility.after _ _ ?_,Visibility.after _ _ ?_⟩
  all_goals cases h : w.lead <;>
    simp [Visibility.Hidden,edit,early,late,later,h,source,ConsonantChoice.nLopa,
      ConsonantChoice.mu,ConsonantChoice.tripadi]

def canLose (first z last : Sound) :=
  let q : Loss := ⟨first,z,last,true,[first,last]⟩
  loss yamPair q || loss jharPair q

def Losable (first z last : Sound) :=
  Consonant (some first) ∧ (YamPair z last ∨ JharPair z last)

theorem canLose_iff (first z last : Sound) : canLose first z last = true ↔ Losable first z last := by
  simp only [canLose,Bool.or_eq_true,exactYam.iff_spec,exactJhar.iff_spec,
    LossSpec,Losable,or_true,and_true,true_and,and_or_left]

def reduce : List Sound → List (Bool × List Sound)
  | first :: z :: last :: xs =>
    (false,first :: z :: last :: xs) ::
      (if canLose first z last then [(true,first :: last :: xs)] else [])
  | xs => [(false,xs)]

def Reduction (xs : List Sound) (lost : Bool) (ys : List Sound) :=
  (lost = false ∧ ys = xs) ∨
  (lost = true ∧ ∃ first z last rest, xs = first :: z :: last :: rest ∧ Losable first z last ∧ ys = first :: last :: rest)

theorem reduce_iff (xs : List Sound) (lost : Bool) (ys : List Sound) :
    (lost,ys) ∈ reduce xs ↔ Reduction xs lost ys := by
  match xs with
  | [] | [_] | [_,_] => simp [reduce,Reduction]
  | first :: z :: last :: tail =>
    simp [reduce,Reduction,List.mem_ite_nil_right,canLose_iff,and_assoc,and_left_comm]

structure Trace where
  retained : Bool
  settled : Front
  prohibitions : Ban → Bool
  copied : Bool
  lost : Bool

def run (w : Window) : List (Trace × List Sound) :=
  let (held,p) := contact w.input
  (copies w p).flatMap fun b =>
    let visible := (Visibility.read (edit w p b) late).2
    (reduce visible).map fun (lost,ys) => (⟨held,p,signal w p,b,lost⟩,ys)

def History (w : Window) (t : Trace) (ys : List Sound) :=
  AtContact w.input t.retained t.settled ∧
  (∀ k, t.prohibitions k = true ↔ Block k (site w t.settled)) ∧
  (t.copied = false ∨ Free (site w t.settled)) ∧
  Reduction (raw w t.settled t.copied) t.lost ys

theorem reasons (w : Window) (p : Front) (f : Ban → Bool) :
    signal w p = f ↔ ∀ k, f k = true ↔ Block k (site w p) := by
  constructor
  · rintro rfl
    exact signal_iff w p
  · intro h
    funext k
    exact Bool.eq_iff_iff.mpr ((signal_iff w p k).trans (h k).symm)

-- connects: Panini.Whole.Visibility | Panini.Certified.Consonants | sound_complete | Optional yam or jhar loss inspects the copy visible at 64 after resolving the two dental contacts and all five doubling prohibitions.
theorem sound_complete (w : Window) (t : Trace) (ys : List Sound) :
    (t,ys) ∈ run w ↔ History w t ys := by
  rcases t with ⟨held,p,why,b,d⟩
  unfold run
  generalize e : contact w.input = pair
  rcases pair with ⟨kept,q⟩
  have v (a : Bool) := (visibility w q a).2.1
  simp only [List.mem_flatMap,List.mem_map,Prod.exists,Prod.mk.injEq,Trace.mk.injEq,
    copies_iff,v,reduce_iff,History,← contact_iff,e,← reasons]
  constructor
  · rintro ⟨_,c,_,_,h,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    exact ⟨⟨rfl,rfl⟩,rfl,c,h⟩
  · rintro ⟨⟨rfl,rfl⟩,rfl,c,h⟩
    exact ⟨_,c,_,_,h,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

/-- With an eligible yam after r or h, the same sound list has both
an uncopied history and a history that copies and subsequently loses
a token. The latter's intermediate is strictly longer. -/
theorem convergent {w : Window} {p : Front} {held : Bool}
    (c : AtContact w.input held p) (f : Free (site w p))
    (rh : w.lead ≠ .direct) (yam : YamPair p.first p.first) :
    let one : Trace := ⟨held,p,signal w p,false,false⟩
    let two : Trace := ⟨held,p,signal w p,true,true⟩
    (one,raw w p false) ∈ run w ∧ (two,raw w p false) ∈ run w ∧
      (raw w p true).length = (raw w p false).length + 1 := by
  dsimp only
  rw [sound_complete,sound_complete]
  refine ⟨⟨c,signal_iff w p,.inl rfl,.inl ⟨rfl,rfl⟩⟩,
    ⟨c,signal_iff w p,.inr f,.inr ⟨rfl,?_⟩⟩,by simp [raw,Nat.add_assoc]⟩
  cases e : w.lead with
  | direct => contradiction
  | r =>
    refine ⟨.r,p.first,p.first,p.rest,?_,⟨by decide,.inl yam⟩,?_⟩ <;>
      simp [raw,e,Lead.sounds]
  | h =>
    refine ⟨.h,p.first,p.first,p.rest,?_,⟨by decide,.inl yam⟩,?_⟩ <;>
      simp [raw,e,Lead.sounds]

def hear (w : Window) :=
  (run w).map fun (t,ys) => (t.retained,t.copied,t.lost,ys)

def arya : Window :=
  {vowel := ⟨.a,.long,.udatta,false⟩,lead := .r,input := ⟨.y,[.a]⟩}

def son : Window :=
  {vowel := ⟨.u,.short,.udatta,false⟩,input := ⟨.t,[.r,.a]⟩,
   lemma := .putra,following := .adini,use := .abuse}

def three : Window :=
  {vowel := ⟨.i,.short,.udatta,false⟩,input := ⟨.n,[.d,.r,.a]⟩,teacher := .sakatayana}

theorem examples :
    hear arya =
      [(false,false,false,[Sound.r,.y,.a]),(false,true,false,[.r,.y,.y,.a]),
       (false,true,true,[.r,.y,.a])] ∧
    hear {arya with input := ⟨.«ṣ»,[.a]⟩} = [(false,false,false,[Sound.r,.«ṣ»,.a])] ∧
    hear son = [(false,false,false,[Sound.t,.r,.a])] ∧
    hear {son with use := .description} =
      [(false,false,false,[Sound.t,.r,.a]),(false,true,false,[.t,.t,.r,.a])] ∧
    hear three = [(false,false,false,[Sound.n,.d,.r,.a])] ∧
    hear {three with teacher := .unrestricted} =
      [(false,false,false,[Sound.n,.d,.r,.a]),(false,true,false,[.n,.n,.d,.r,.a])] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def junction (x z : Sound) : Window :=
  {vowel := ⟨.a,.short,.udatta,false⟩,input := ⟨x,[z,.a]⟩}

theorem dental_controls :
    hear (junction .t .«ṣ») =
      [(true,false,false,[Sound.t,.«ṣ»,.a]),(true,true,false,[.t,.t,.«ṣ»,.a])] ∧
    hear (junction .«ś» .n) =
      [(true,false,false,[Sound.«ś»,.n,.a]),(true,true,false,[.«ś»,.«ś»,.n,.a])] ∧
    hear (junction .s .«ṣ») =
      [(false,false,false,[Sound.«ṣ»,.«ṣ»,.a]),(false,true,false,[.«ṣ»,.«ṣ»,.«ṣ»,.a]),
        (false,true,true,[.«ṣ»,.«ṣ»,.a])] ∧
    hear (junction .«ś» .s) =
      [(false,false,false,[Sound.«ś»,.«ś»,.a]),(false,true,false,[.«ś»,.«ś»,.«ś»,.a]),
        (false,true,true,[.«ś»,.«ś»,.a])] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem views :
    hear {arya with lead := .h} =
      [(false,false,false,[Sound.h,.y,.a]),(false,true,false,[.h,.y,.y,.a]),
       (false,true,true,[.h,.y,.a])] ∧
    hear {arya with teacher := .sakalya} = [(false,false,false,[Sound.r,.y,.a])] ∧
    hear {arya with teacher := .teachers} = hear arya ∧
    hear {son with
      use := .description,teacher := .teachers,vowel := ⟨.a,.long,.udatta,false⟩,lemma := .other,following := .other} =
      [(false,false,false,[Sound.t,.r,.a])] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem concurrent_bars :
    (run {son with teacher := .sakalya}).map
      (fun (t,_) => bans.filter t.prohibitions) = [[.putra,.all]] := rfl

/-!
## Which nucleus reaches the last rule?

The two flanks extend to the limits of the connected stretch, nearest
sound first. A consonant counts as a following sound for 57, but
must be skipped for 66 and 67. A repeated nasalization produces only
one alternative. We use the certified 57 without an additional quantity
test. In the aperture column only members of the a family have a value.
Grammatical short a enters this pass vivṛta.

As in Batch.B200, a nucleus carries a vowel base. The segment constructors
record the upstream vowel/consonant analysis. Their sound representatives
are assumed consistent with it.
-/

inductive Segment where
  | consonant (x : Sound)
  | vowel (v : Nucleus)
  deriving DecidableEq

def Segment.base : Segment → Sound
  | .consonant x => x | .vowel v => v.base

def Segment.note : Segment → Option Nucleus
  | .consonant _ => none | .vowel v => some v

structure Utterance where
  before : List Segment
  here : Nucleus
  after : List Segment
  pragrhya : Bool := false
  school : School := .common

def nasal (v : Nucleus) := {v with nasalized := true}

def choice (x : Utterance) : FinalAlternations.Silence :=
  ⟨x.here,x.pragrhya,x.after.head?.map Segment.base,nasal x.here⟩

def OpenPause (x : Utterance) :=
  x.after = [] ∧ x.pragrhya = false ∧
    (x.here.base = .a ∨ x.here.base = .i ∨ x.here.base = .u)

def trials (x : Utterance) :=
  x.here :: if !x.here.nasalized && FinalAlternations.pauseRun (choice x)
            then [nasal x.here] else []

def AtPause (x : Utterance) (v : Nucleus) :=
  v = x.here ∨ (OpenPause x ∧ v = nasal x.here)

theorem pause_iff (x : Utterance) :
    FinalAlternations.pauseRun (choice x) = true ↔ OpenPause x := by
  rw [FinalAlternations.exactNasalPause.iff_spec]
  cases e : x.after <;> simp [FinalAlternations.PauseSpec,choice,e,nasal,OpenPause]

theorem trials_iff (x : Utterance) (v : Nucleus) : v ∈ trials x ↔ AtPause x v := by
  cases e : x.here.nasalized
  · simp [trials,AtPause,pause_iff,e,List.mem_ite_nil_right]
  · have h : nasal x.here = x.here := by
      generalize x.here = u at *
      cases u
      simp [nasal] at *
      exact e
    simp [trials,e,h,AtPause]

def Closest (xs : List Segment) (a : B200.Accent) :=
  ∃ skip : List Sound, ∃ v tail, xs = skip.map Segment.consonant ++ .vowel v :: tail ∧
    v.tone = a

theorem nearest (xs : List Segment) (a : B200.Accent) :
    NextIs (xs.filterMap Segment.note) a ↔ Closest xs a := by
  induction xs with
  | nil =>
    refine iff_of_false (by simp [NextIs]) ?_
    rintro ⟨skip,v,tail,e,_⟩
    cases skip <;> simp at e
  | cons tok xs ih =>
    cases tok with
    | consonant z =>
      simp only [List.filterMap_cons,Segment.note,ih]
      constructor
      · rintro ⟨skip,v,tail,rfl,h⟩
        exact ⟨z :: skip,v,tail,rfl,h⟩
      · rintro ⟨skip,v,tail,e,h⟩
        cases skip with
        | nil => simp at e
        | cons _ skip => exact ⟨skip,v,tail,(List.cons.inj e).2,h⟩
    | vowel v =>
      simp only [List.filterMap_cons,Segment.note]
      constructor
      · rintro ⟨u,tail,e,h⟩
        exact ⟨[],v,xs,rfl,((congrArg Nucleus.tone (List.cons.inj e).1).trans h)⟩
      · rintro ⟨skip,u,tail,e,h⟩
        cases skip with
        | nil =>
          cases e
          exact ⟨_,_,rfl,h⟩
        | cons => simp at e

inductive Decision where
  | dependent | protectedLow | untouched
  deriving DecidableEq

def query (x : Utterance) (v out : Nucleus) : Pitch :=
  ⟨x.before.filterMap Segment.note,v,x.after.filterMap Segment.note,x.school,out⟩

def falling (v : Nucleus) := {v with tone := B200.Accent.svarita}

def tune (x : Utterance) (v : Nucleus) : Decision × Nucleus :=
  if pitchRun (query x v (falling v)) then (.dependent,falling v)
  else if shieldRun (query x v v) then (.protectedLow,v) else (.untouched,v)

def LowAfterHigh (x : Utterance) (v : Nucleus) :=
  Closest x.before .udatta ∧ v.tone = .anudatta

def Protected (x : Utterance) :=
  x.school = .common ∧ (Closest x.after .udatta ∨ Closest x.after .svarita)

def Pitched (x : Utterance) (v : Nucleus) (d : Decision) (u : Nucleus) :=
  (LowAfterHigh x v ∧ ¬ Protected x ∧ d = .dependent ∧ u = falling v) ∨
  (LowAfterHigh x v ∧ Protected x ∧ d = .protectedLow ∧ u = v) ∨
  (¬ LowAfterHigh x v ∧ d = .untouched ∧ u = v)

theorem tune_iff (x : Utterance) (v : Nucleus) (d : Decision) (u : Nucleus) :
    tune x v = (d,u) ↔ Pitched x v d u := by
  have raise : pitchRun (query x v (falling v)) = true ↔
      LowAfterHigh x v ∧ ¬ Protected x := by
    rw [exactPitch.iff_spec]
    simp [PitchSpec,Eligible,Shield,query,nearest,falling,LowAfterHigh,Protected]
  have keep : shieldRun (query x v v) = true ↔ LowAfterHigh x v ∧ Protected x := by
    rw [exactPitchVeto.iff_spec]
    simp [ShieldSpec,Eligible,Shield,query,nearest,LowAfterHigh,Protected]
  by_cases e : LowAfterHigh x v <;> by_cases h : Protected x <;>
    simp [tune,raise,keep,Pitched,e,h,eq_comm (b := d),eq_comm (b := u)]

abbrev Audible := Nucleus × Option Aperture

def pronounce (u : Nucleus) : Audible :=
  if finish ⟨u,.vivrta,(u,some .samvrta)⟩ then (u,some .samvrta)
  else if u.base == .a then (u,some .vivrta) else (u,none)

def Realized (u : Nucleus) (o : Audible) :=
  o.1 = u ∧
  ((u.base = .a ∧ u.quantity = .short ∧ o.2 = some .samvrta) ∨
   (u.base = .a ∧ u.quantity ≠ .short ∧ o.2 = some .vivrta) ∨
   (u.base ≠ .a ∧ o.2 = none))

theorem pronounce_iff (u : Nucleus) (o : Audible) : pronounce u = o ↔ Realized u o := by
  rcases o with ⟨v,k⟩
  by_cases e : u.base = .a <;> by_cases h : u.quantity = .short <;>
    simp [pronounce,exactAperture.iff_spec,FinishSpec,Realized,e,h,
      eq_comm (b := v),eq_comm (b := k)]

def recite (x : Utterance) : List (Nucleus × Decision × Audible) :=
  (trials x).map fun v =>
    let (d,u) := tune x v
    (v,d,pronounce u)

def Pronunciation (x : Utterance) (v : Nucleus) (d : Decision) (o : Audible) :=
  AtPause x v ∧ ∃ u, Pitched x v d u ∧ Realized u o

-- connects: Panini.Certified.FinalAlternations | Panini.Certified.Consonants | recite_iff | Both pause alternatives reach the same pitch comparison with their own nasal flag, which survives the final aperture change.
theorem recite_iff (x : Utterance) (v : Nucleus) (d : Decision) (o : Audible) :
    (v,d,o) ∈ recite x ↔ Pronunciation x v d o := by
  simp only [recite,List.mem_map,trials_iff,Pronunciation,
    ← tune_iff,← pronounce_iff]
  constructor
  · rintro ⟨u,h,e⟩
    cases t : tune x u with
    | mk k n =>
      rw [t] at e
      cases e
      exact ⟨h,n,t,rfl⟩
  · rintro ⟨h,n,t,rfl⟩
    exact ⟨v,h,by rw [t]⟩

theorem count (x : Utterance) :
    (recite x).length = 2 ↔ x.here.nasalized = false ∧ OpenPause x := by
  simp only [recite,List.length_map,trials]
  split
  · rename_i h
    exact iff_of_true rfl (by simpa [pause_iff] using h)
  · rename_i h
    exact iff_of_false (by simp) (by simpa [pause_iff] using h)

theorem features {x : Utterance} {v : Nucleus} {d : Decision} {o : Audible}
    (h : (v,d,o) ∈ recite x) :
    o.1.base = x.here.base ∧ o.1.quantity = x.here.quantity ∧
    o.1.nasalized = v.nasalized ∧
    (o.2 = some .samvrta ↔ x.here.base = .a ∧ x.here.quantity = .short) := by
  obtain ⟨a,u,p,r⟩ := (recite_iff ..).mp h
  have e : v.base = x.here.base ∧ v.quantity = x.here.quantity := by
    rcases a with rfl|⟨_,rfl⟩ <;> exact ⟨rfl,rfl⟩
  have k : u.base = x.here.base ∧ u.quantity = x.here.quantity ∧
      u.nasalized = v.nasalized := by
    rcases p with ⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,rfl⟩ <;> exact ⟨e.1,e.2,rfl⟩
  rw [r.1,← k.1,← k.2.1]
  refine ⟨rfl,rfl,k.2.2,?_⟩
  rcases r.2 with ⟨b,q,m⟩|⟨b,q,m⟩|⟨b,m⟩
  · simp [b,q,m]
  · simp [b,q,m]
  · simp [b,m]

def high : Nucleus := ⟨.i,.short,.udatta,false⟩
def finalA : Utterance :=
  {before := [.consonant .t,.vowel high],here := ⟨.a,.short,.anudatta,false⟩,after := []}

theorem vowel_cases :
    recite finalA =
      [(finalA.here,.dependent,⟨.a,.short,.svarita,false⟩,some .samvrta),
       (nasal finalA.here,.dependent,⟨.a,.short,.svarita,true⟩,some .samvrta)] ∧
    recite {finalA with after := [.consonant .k]} =
      [(finalA.here,.dependent,⟨.a,.short,.svarita,false⟩,some .samvrta)] ∧
    recite {finalA with after := [.consonant .k,.vowel high]} =
      [(finalA.here,.protectedLow,finalA.here,some .samvrta)] ∧
    recite {finalA with after := [.consonant .k,.vowel high],school := .galava} =
      [(finalA.here,.dependent,⟨.a,.short,.svarita,false⟩,some .samvrta)] ∧
    recite {finalA with here := ⟨.a,.long,.anudatta,false⟩} =
      [(⟨.a,.long,.anudatta,false⟩,.dependent,⟨.a,.long,.svarita,false⟩,some .vivrta),
       (⟨.a,.long,.anudatta,true⟩,.dependent,⟨.a,.long,.svarita,true⟩,some .vivrta)] ∧
    (recite {finalA with pragrhya := true}).length = 1 ∧
    (recite {finalA with here := nasal finalA.here}).length = 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-!
## Close the window at its last vowel

Join the passes on a stretch with two nuclei. The last sound in the
emitted stretch must be the supplied nucleus, and the intervening
sounds must all be consonants. This makes the updated cluster the
actual left flank of the second nucleus. Any onward context is beyond
this vowel, so it cannot affect either of the two consonant lookaheads.
It still distinguishes pause from contact and can supply a pitch shield.
-/

structure End where
  target : Nucleus
  onward : List Segment := []
  prag : Bool := false
  school : School := .common

def field (w : Window) (e : End) (cs : List Sound) : Utterance :=
  ⟨cs.reverse.map Segment.consonant ++ [.vowel w.vowel],e.target,e.onward,e.prag,e.school⟩

def readEnd (e : End) (xs : List Sound) : Option (List Sound) :=
  if xs.getLast? == some e.target.base && xs.dropLast.all (fun x => consonantal (some x))
  then some xs.dropLast else none

def Cluster (cs : List Sound) := ∀ x ∈ cs, Consonant (some x)

theorem readEnd_iff (e : End) (xs cs : List Sound) :
    readEnd e xs = some cs ↔ xs = cs ++ [e.target.base] ∧ Cluster cs := by
  have ok (x : Sound) : consonantal (some x) = true ↔ Consonant (some x) := by
    cases x <;> decide
  have yes : (xs.getLast? == some e.target.base &&
      xs.dropLast.all (fun x => consonantal (some x))) = true ↔
      (∃ ys, xs = ys ++ [e.target.base]) ∧ Cluster xs.dropLast := by
    simp [List.getLast?_eq_some_iff,ok,Cluster]
  constructor
  · unfold readEnd
    split
    · rename_i h
      obtain ⟨⟨ys,rfl⟩,c⟩ := yes.mp h
      simp at c
      intro v
      simp at v
      subst cs
      exact ⟨rfl,c⟩
    · simp
  · rintro ⟨rfl,c⟩
    rw [readEnd,if_pos (yes.mpr ⟨⟨cs,rfl⟩,by simpa using c⟩)]
    simp

abbrev Output := Trace × List Sound × Nucleus × Decision × Audible

def speak (w : Window) (e : End) : List Output :=
  (run w).flatMap fun (t,xs) =>
    (readEnd e xs).toList.flatMap fun cs =>
      (recite (field w e cs)).map fun (v,d,o) => (t,cs,v,d,o)

def Spoken (w : Window) (e : End) (t : Trace) (cs : List Sound)
    (v : Nucleus) (d : Decision) (o : Audible) :=
  History w t (cs ++ [e.target.base]) ∧ Cluster cs ∧ Pronunciation (field w e cs) v d o

-- connects: Panini.Certified.Consonants | Panini.Certified.FinalAlternations | speak_iff | After copying and visible optional loss the surviving consonants must lead to the very vowel tried for pause nasalization and final realization.
theorem speak_iff (w : Window) (e : End) (t : Trace) (cs : List Sound)
    (v : Nucleus) (d : Decision) (o : Audible) :
    (t,cs,v,d,o) ∈ speak w e ↔ Spoken w e t cs v d o := by
  rcases o with ⟨u,k⟩
  simp only [speak,List.mem_flatMap,List.mem_map,Prod.exists,Prod.mk.injEq,
    sound_complete,Option.mem_toList,Option.mem_def,readEnd_iff,recite_iff]
  constructor
  · rintro ⟨_,_,h,_,⟨rfl,c⟩,_,_,_,_,p,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨h,c,p⟩
  · rintro ⟨h,c,p⟩
    exact ⟨_,_,h,_,⟨rfl,c⟩,_,_,_,_,p,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The nearest vowel is invariant through every admitted cluster
history. The two passes may vary the consonant count without creating
a new pitch neighbor. -/
theorem nearest_preserved (w : Window) (e : End) (cs : List Sound) :
    recite (field w e cs) = recite (field w e []) := by
  have h (xs : List Sound) :
      (xs.map Segment.consonant).filterMap Segment.note = [] := by
    induction xs with
    | nil => rfl
    | cons z zs ih => simp [Segment.note,ih]
  simp [recite,trials,choice,tune,query,field,List.filterMap_append,h]

/-- Erase the history only after the final nucleus has been realized. -/
def surfaces (w : Window) (e : End) :=
  ((speak w e).map fun (_,cs,_,_,o) => (cs,o)).eraseDups

private theorem retained_surface (o : List Sound × Audible)
    (xs prior : List (List Sound × Audible)) :
    o ∈ List.eraseDups.loop xs prior ↔ o ∈ xs ∨ o ∈ prior := by
  induction xs generalizing prior with
  | nil => simp [List.eraseDups.loop]
  | cons z zs ih =>
    simp only [List.eraseDups.loop]
    split
    · rename_i h
      have m : z ∈ prior := by simpa using h
      rw [ih,List.mem_cons]
      constructor
      · exact Or.imp_left Or.inr
      · rintro ((rfl|q)|q)
        · exact .inr m
        · exact .inl q
        · exact .inr q
    · simp only [ih,List.mem_cons]
      rw [or_assoc,or_left_comm]

/-- Merging convergent histories loses no possible pronunciation. -/
theorem surfaces_iff (w : Window) (e : End) (cs : List Sound) (o : Audible) :
    (cs,o) ∈ surfaces w e ↔ ∃ t v d, Spoken w e t cs v d o := by
  simp only [surfaces,List.eraseDups,retained_surface,List.not_mem_nil,or_false,
    List.mem_map]
  constructor
  · rintro ⟨⟨t,z,v,d,sound⟩,h,eq⟩
    change (z,sound) = (cs,o) at eq
    cases eq
    exact ⟨t,v,d,(speak_iff ..).mp h⟩
  · rintro ⟨t,v,d,h⟩
    exact ⟨(t,cs,v,d,o),(speak_iff ..).mpr h,rfl⟩

def ending : End := ⟨finalA.here,[],false,.common⟩
def sounded (n : Bool) : Audible := (⟨.a,.short,.svarita,n⟩,some .samvrta)

theorem six_histories :
    (speak arya ending).length = 6 ∧
    surfaces arya ending =
      [([Sound.r,.y],sounded false),([.r,.y],sounded true),
       ([.r,.y,.y],sounded false),([.r,.y,.y],sounded true)] ∧
    (speak arya {ending with prag := true}).length = 3 ∧
    (surfaces arya {ending with prag := true}).length = 2 ∧
    speak arya {ending with target := high} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.FinalWindow
