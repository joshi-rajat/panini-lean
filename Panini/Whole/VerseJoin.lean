import Panini.Whole.Pass
import Panini.Whole.NearGlide
import Panini.Certified.Opening
import Panini.Certified.VowelJunctions

/-!
# From an analysed word to the contact in a recitation

Readings follow the Kāśikā and the numbering in the project. The pair
apaskirate / apakirati below follows the illustrative middle / active
contrast of 6.1.142, including the qualification on purpose. This is a
restricted paradigm for scratching, with the two inflected bases given.
It is not a procedure for assigning voice in general. The lexical choice
matters again at the next word, where final e and i behave differently.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.142.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.135.htm

Other first words are analysed inputs ending in a, i, nominal dual ī or
ordinary e. Only dual ī has an independent pragṛhya ground here. A pluta
on a, i or dual ī is given. The following words are independent padas
with no sit restriction. Take the literal i-class exception of 130 in
both environments, omitting the proposed extension to other vowels.
On an open route 127 allows short i in hiatus as well as yaṇ before a.
The ṛc coordinates concern two actual adjacent vowels. Absent addresses
include ordinary speech. The cited Vedic protection uses 115–116, with
no Yajus clauses. Word pairs in the tests are probes of these conditions,
not claims that all combinations occur in the Veda.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.115.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.116.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.125.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.127.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.129.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.130.htm

Outputs retain protraction on a protected vowel, omit pitch and nasality,
and stop before tripādī options such as loss of a resulting y. No parsing,
global ordering, other suṭ environments, div or pronoun rules are claimed.
-/

namespace Panini.Whole.VerseJoin
open Certified
open Hiatus (Actor Purpose)
open Sandhi (Letter basic aa ii)

inductive Final where
  | a (pluta : Bool)
  | i (pluta : Bool)
  | dual (pluta : Bool)
  | e
  deriving DecidableEq

structure Word where
  body : List Sound
  last : Final
  deriving DecidableEq

inductive Left where
  | given (w : Word)
  | scratching (agent : Actor) (aim : Purpose)

def probe (a : Actor) (p : Purpose) : VowelJunctions.Placement :=
  let pre := [Sound.a,.p,.a]
  let root := [Sound.k,.i,.r,.a,.t,.e]
  ⟨⟨6,1,142⟩,
   {preverb := some "apa",pre := pre.map Batch.B126.Phone.p,verb := .kirati,
    root := root.map Batch.B126.Phone.p,senses := [.scratching],actor := a,purpose := p,
    pos := pre.length,out := (pre ++ [Sound.s] ++ root).map Batch.B126.Phone.p}, .«ṭ», .detached⟩

def inserts (a : Actor) (p : Purpose) :=
  VowelJunctions.place (probe a p) && Hiatus.scratch (probe a p).site

def Special (a : Actor) (p : Purpose) :=
  (a = .quadruped ∨ a = .bird) ∧
  (p = .delight ∨ p = .livelihood ∨ p = .shelter)

-- connects: Panini.Certified.Hiatus | Panini.Certified.VowelJunctions | insertion_iff | Test the scratching use and the detached position before k in the full middle form.
theorem insertion_iff (a : Actor) (p : Purpose) :
    inserts a p = true ↔ Special a p := by
  rw [inserts,Bool.and_eq_true,VowelJunctions.exactPlacement.iff_spec,
    Hiatus.exactScratch.iff_spec]
  have h : VowelJunctions.Placed (probe a p) :=
    (VowelJunctions.exactPlacement.iff_spec _).mp rfl
  have k : Hiatus.Inserts (probe a p).site .kirati :=
    ⟨rfl,rfl,by simp [probe],_,rfl,rfl,rfl⟩
  rw [and_iff_right h,Hiatus.ScratchSpec,and_iff_right (by rfl),
    and_iff_right (by exact List.mem_cons_self),and_iff_right k]
  rfl

def form : Left → Word
  | .given w => w
  | .scratching a p =>
    if inserts a p then
      ⟨(probe a p).site.out.dropLast.map Batch.B126.Phone.radical,.e⟩
    else ⟨[.a,.p,.a,.k,.i,.r,.a,.t],.i false⟩

def Inflected (l : Left) (w : Word) : Prop :=
  match l with
  | .given u => w = u
  | .scratching a p =>
    (Special a p ∧ w = ⟨[.a,.p,.a,.s,.k,.i,.r,.a,.t],.e⟩) ∨
    (¬Special a p ∧ w = ⟨[.a,.p,.a,.k,.i,.r,.a,.t],.i false⟩)

theorem inflected (l : Left) (w : Word) : Inflected l w ↔ w = form l := by
  cases l with
  | given => rfl
  | scratching a p =>
    simp only [Inflected,form]
    split <;> rename_i h
    · rw [insertion_iff] at h
      simp only [h,true_and,not_true_eq_false,false_and,or_false]
      rfl
    · rw [insertion_iff] at h
      simp [h]

inductive Next where
  | iti (use : Hiatus.Use) (authoredInVeda : Bool)
  | idam | agre | ayam | ayasmayam
  deriving DecidableEq

inductive Initial where | a | i
  deriving DecidableEq

def Initial.sound : Initial → Sound
  | .a => .a
  | .i => .i

def Next.start : Next → Initial
  | .iti .. | .idam => .i
  | _ => .a

def Next.tail : Next → List Sound
  | .iti .. => [.t,.i]
  | .idam => [.d,.a,.m]
  | .agre => [.g,.r,.e]
  | .ayam => [.y,.a,.m]
  | .ayasmayam => [.y,.a,.s,.m,.a,.y,.a,.m]

def Next.key : Next → String
  | .iti .. => "iti"
  | .idam => "idam"
  | .agre => "agre"
  | .ayam => "ayam"
  | .ayasmayam => "ayasmayam"

structure Place where
  x : Option Nat := none
  y : Option Nat := none

def Same (p : Place) := ∃ i, p.x = some i ∧ p.y = some i

def Final.original : Final → Pragrhya.Phone
  | .a _ => .listed .a
  | .i _ => .listed .i
  | .dual _ => .longI
  | .e => .listed .e

def Final.atEdge : Final → Hiatus.Letter
  | .a p => {Hiatus.lit .a with pluta := p}
  | .i p => {Hiatus.lit .i with pluta := p}
  | .dual p => {Hiatus.longI with pluta := p}
  | .e => Hiatus.lit .e

def Final.audible : Final → Letter
  | .a true => .pluta .a
  | .i true | .dual true => .pluta .i
  | .a false => basic .a
  | .i false => basic .i
  | .dual false => ii
  | .e => basic .e

def designation (w : Word) (n : Next) : Opening.DualQuery :=
  let tag := match w.last with
    | .dual _ => Pragrhya.Ending.nominalDual
    | _ => .other
  ⟨.word (w.body.map .listed) w.last.original {ending := tag},
    (n.start.sound :: n.tail).map .listed,.marked⟩

def marked (w : Word) (n : Next) := Opening.regularDual (designation w n)

theorem marked_iff (w : Word) (n : Next) :
    marked w n = true ↔ ∃ b, w.last = .dual b := by
  rw [marked,Opening.exactDual.iff_spec]
  cases e : w.last <;>
    simp [Opening.regularDualSpec,designation,Pragrhya.Form.analysis,
      Pragrhya.Form.last,e,Final.original]

def site (w : Word) (n : Next) : Hiatus.Site :=
  {c := Hiatus.hold w.last.atEdge (Hiatus.lit n.start.sound),
   pragrhya := marked w n, next := n.key,
   use := match n with | .iti u _ => u | _ => .ordinary,
   authoredInVeda := match n with | .iti _ v => v | _ => false}

def stanza (w : Word) (n : Next) (p : Place) : Hiatus.Verse :=
  {c := (site w n).c, right := n.key,rqX := p.x,rqY := p.y,afterA := n.tail.head?}

def verse (w : Word) (n : Next) (p : Place) :=
  Hiatus.keepIf Hiatus.line (stanza w n p) || Hiatus.keepIf Hiatus.seven (stanza w n p)

def Metrical (w : Word) (n : Next) (p : Place) :=
  w.last = .e ∧ Same p ∧ (n = .agre ∨ n = .ayam)

theorem verse_iff (w : Word) (n : Next) (p : Place) :
    verse w n p = true ↔ Metrical w n p := by
  rw [verse,Bool.or_eq_true,Hiatus.exactLine.iff_spec,Hiatus.exactSeven.iff_spec]
  cases e : w.last <;> cases n <;>
    simp [Hiatus.LineSpec,Hiatus.SevenSpec,Hiatus.Within,Same,Hiatus.Context,Hiatus.preserve,
      Hiatus.En,Hiatus.ShortA,stanza,site,Hiatus.hold,Hiatus.lit,Hiatus.longI,
      Metrical,e,Final.atEdge,Next.start,Initial.sound,Next.tail,Next.key]

/- A quotation can remove only the protection due to protraction.
   Test the release edit itself, so that an independent designation
   never opens a route to contraction. -/
def quote (w : Word) (n : Next) := Hiatus.quotation (Hiatus.unmarked (site w n))
def choice (w : Word) (n : Next) := Hiatus.cakra (Hiatus.unmarked (site w n))
def lock (w : Word) (n : Next) := Hiatus.protection (site w n)

def Protected : Final → Prop
  | .a p | .i p => p = true
  | .dual _ => True
  | .e => False

def Prolonged : Final → Prop
  | .a p | .i p => p = true
  | _ => False

private theorem trigger (w : Word) (n : Next) : Hiatus.AtTrigger (site w n) := by
  refine ⟨rfl,?_,?_,rfl⟩
  · cases h : w.last <;> simp only [site,Hiatus.hold,h,Final.atEdge] <;>
      exact ⟨_,rfl,by decide⟩
  · cases h : n.start <;> simp only [site,Hiatus.hold,h,Initial.sound] <;>
      exact ⟨_,rfl,by decide⟩

private theorem clear_iff (w : Word) (n : Next) :
    Hiatus.NoPlutaEffect (Hiatus.unmarked (site w n)) ↔ ¬∃ b, w.last = .dual b := by
  rw [← marked_iff w n]
  simp [Hiatus.NoPlutaEffect,Hiatus.preserve,Hiatus.release,Hiatus.unmarked,site]

-- connects: Panini.Certified.Opening | Panini.Certified.Hiatus | quote_iff | Independent designation prevents release even under a supplied quotative iti.
theorem quote_iff (w : Word) (n : Next) :
    quote w n = true ↔ Prolonged w.last ∧ n = .iti .quote false := by
  have t : Hiatus.AtTrigger (Hiatus.unmarked (site w n)) := trigger w n
  rw [quote,Hiatus.exactQuotation.iff_spec,Hiatus.QuoteSpec,and_iff_right t,clear_iff]
  cases e : w.last <;> cases n <;>
    simp [Hiatus.unmarked,site,Hiatus.hold,e,Final.atEdge,Next.key,
      Next.start,Initial.sound,Hiatus.lit,Prolonged,and_assoc]

theorem choice_iff (w : Word) (n : Next) :
    choice w n = true ↔ w.last = .i true := by
  have t : Hiatus.AtTrigger (Hiatus.unmarked (site w n)) := trigger w n
  rw [choice,Hiatus.exactCakra.iff_spec,Hiatus.CakraSpec,and_iff_right t,clear_iff]
  cases e : w.last <;>
    simp [Hiatus.unmarked,site,Hiatus.hold,e,Final.atEdge,Hiatus.lit,
      Hiatus.longI,Hiatus.preserve]

theorem lock_iff (w : Word) (n : Next) : lock w n = true ↔ Protected w.last := by
  rw [lock,Hiatus.exactProtection.iff_spec,Hiatus.ProtectionSpec,and_iff_right (trigger w n)]
  have h : (site w n).pragrhya = true ↔ ∃ b, w.last = .dual b := marked_iff w n
  rw [h,and_iff_left (show Hiatus.preserve (site w n).c from rfl)]
  cases e : w.last <;> simp [Protected,site,Hiatus.hold,e,Final.atEdge,Hiatus.lit]

def keep (w : Word) (n : Next) (p : Place) :=
  verse w n p || (lock w n && (!quote w n || choice w n))

def free (w : Word) (n : Next) (p : Place) :=
  !verse w n p && (!lock w n || quote w n || choice w n)

def Separate (w : Word) (n : Next) (p : Place) :=
  Metrical w n p ∨ (match w.last with
   | .a b => b = true ∧ n ≠ .iti .quote false
   | .i b => b = true
   | .dual _ => True
   | .e => False)

def OpenRoute (w : Word) (n : Next) (p : Place) :=
  ¬Metrical w n p ∧ (match w.last with
   | .a b => b = false ∨ n = .iti .quote false
   | .i _ => True
   | .dual _ => False
   | .e => True)

theorem keep_iff (w : Word) (n : Next) (p : Place) :
    keep w n p = true ↔ Separate w n p := by
  simp only [keep,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,verse_iff,quote_iff,choice_iff,lock_iff,Separate]
  cases w.last with
  | a b | i b | dual b => cases b <;> simp [Prolonged,Protected]
  | e => simp [Prolonged,Protected]

theorem free_iff (w : Word) (n : Next) (p : Place) :
    free w n p = true ↔ OpenRoute w n p := by
  simp only [free,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,verse_iff,quote_iff,choice_iff,lock_iff,OpenRoute]
  cases w.last with
  | a b | i b | dual b => cases b <;> simp [Prolonged,Protected]
  | e => simp [Prolonged,Protected]

/- Use the existing ordinary i+a decision on its original domain.
   The new case starts with an actual protracted i and uses the
   release branch of 130 as the prior evidence needed by 127. -/
def shortened (w : Word) (n : Next) : Hiatus.Sakala :=
  let s := site w n
  {s := {s with c := {s.c with out := .protect (Hiatus.lit .i) s.c.y}}}

def apart (w : Word) (n : Next) : Bool :=
  match w.last,n.start with
  | .i false,.a => Near.test {} .a .keep
  | .i true,.a => Hiatus.different (shortened w n)
  | _,_ => false

-- connects: Panini.Whole.NearGlide | Panini.Certified.Hiatus | apart_iff | Extend the short unmerged reading to a newly released i-pluta before a.
theorem apart_iff (w : Word) (n : Next) :
    apart w n = true ↔ (∃ p, w.last = .i p) ∧ n.start = .a := by
  have near : Near.test {} .a .keep = true := (Near.exactly ..).mpr (.inr ⟨by simp,rfl⟩)
  have alt (u : w.last = .i true) (v : n.start = .a) :
      Hiatus.different (shortened w n) = true := by
    rw [Hiatus.exactDifferent.iff_spec]
    have released : Hiatus.Prior (shortened w n).s :=
      .inr (.inr ((choice_iff w n).mpr u))
    refine ⟨⟨trigger w n,rfl,released⟩,?_,?_,by simp [shortened],rfl,?_⟩
    · exact .inl (by simp [shortened,site,u,Hiatus.hold,Final.atEdge,
        Hiatus.base,Hiatus.lit,Batch.B126.Phone.radical])
    · simp [Hiatus.Same,shortened,site,u,v,Hiatus.hold,Final.atEdge,Hiatus.base,
        Hiatus.lit,Batch.B126.Phone.radical,Initial.sound]
    · refine .inl ⟨Hiatus.lit .i,rfl,?_,rfl,?_,?_⟩ <;>
        simp [shortened,site,u,Hiatus.hold,Final.atEdge,Hiatus.base,Hiatus.lit,
          Batch.B126.Phone.radical]
  unfold apart
  cases u : w.last with
  | i b =>
    cases b <;> cases v : n.start <;> simp [near]
    exact alt u v
  | _ => cases n.start <;> simp

/- The ordinary competition considers whole spans. A homogeneous pair
   defeats yaṇ. Final e+a defeats ay+a. The two veto tests ask for the
   competing output, independently of the candidate being checked. -/
def testSpan (f : Final) (initial : Initial) (o : List Letter) :=
  let t : Sandhi.Window := ⟨f.audible,basic initial.sound,true,o⟩
  Sandhi.homogeneous t || Sandhi.basicGuna t ||
  Sandhi.endEng {w := t,padaEnd := true} ||
  (Sandhi.beforeVowel Sandhi.yan t && !Sandhi.homogeneous {t with out := [ii]}) ||
  (Sandhi.beforeVowel Sandhi.ec t &&
    !Sandhi.endEng {w := {t with out := [basic .e]},padaEnd := true})

def standard : Final → Initial → List Letter
  | .a _,.a => [aa]
  | .a _,.i => [basic .e]
  | .e,.a => [basic .e]
  | .e,.i => [basic .a,basic .y,basic .i]
  | _,.a => [basic .y,basic .a]
  | _,.i => [ii]

private theorem fit (initial : Initial) : Sandhi.Ac (basic initial.sound) :=
  .inl (by cases initial <;> decide)

/-- Resolve competing edits for arbitrary candidate outputs on an open route. -/
theorem span_iff (f : Final) (initial : Initial) (o : List Letter) :
    testSpan f initial o = true ↔ o = standard f initial := by
  simp only [testSpan,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,Sandhi.exactHomogeneous.iff_spec,Sandhi.exactGuna.iff_spec,
    Sandhi.exactGlide.iff_spec,Sandhi.exactExpansion.iff_spec,Sandhi.exactEndEng.iff_spec,
    Sandhi.Homogeneous,Sandhi.Guna,Sandhi.EndEng,Sandhi.BeforeVowel,fit,true_and]
  cases f <;> try rename_i b; cases b
  all_goals cases initial <;>
    simp [Sandhi.Family,Sandhi.A,Sandhi.Graded,Sandhi.gunaRows,
      Sandhi.Eng,Sandhi.MapsTo,Sandhi.yanRows,Sandhi.ecRows,Final.audible,
      Initial.sound,Sandhi.Letter.base,Batch.B126.Phone.radical,basic,ii,aa,standard]

/- Enumerate just the possible shapes, never a rule number supplied by
   the caller. The decision below consumes the actual surface vowel. -/
def shapes : List (List Letter) :=
  [[aa],[ii],[basic .e],[basic .y,basic .a],[basic .a,basic .y,basic .i]]

def forms (f : Final) (initial : Initial) := shapes.filter (testSpan f initial)

theorem singleton (f : Final) (initial : Initial) : forms f initial = [standard f initial] := by
  have agree : testSpan f initial = (fun z => decide (z = standard f initial)) := by
    funext z
    exact Bool.eq_iff_iff.mpr ((span_iff f initial z).trans (by simp))
  rw [forms,agree]
  cases f <;> cases initial <;> rfl

inductive Way where
  | unchanged | short | sandhi
  deriving DecidableEq

def words (w : Word) (n : Next) (mid : List Letter) :=
  w.body.map basic ++ mid ++ n.tail.map basic

def staying (w : Word) (n : Next) := [w.last.audible,basic n.start.sound]

def steps (w : Word) (n : Next) (p : Place) : List (Way × List Letter) :=
  (if keep w n p then [(.unchanged,staying w n)] else []) ++
  (if free w n p && apart w n then [(.short,[basic .i,basic .a])] else []) ++
  (if free w n p then (forms w.last n.start).map (Way.sandhi,·) else [])

def Permits (w : Word) (n : Next) (p : Place) : Way → List Letter → Prop
  | .unchanged, z => Separate w n p ∧ z = [w.last.audible,basic n.start.sound]
  | .short, z => OpenRoute w n p ∧ (∃ b, w.last = .i b) ∧ n.start = .a ∧
      z = [basic .i,basic .a]
  | .sandhi, z => OpenRoute w n p ∧ z = standard w.last n.start

private theorem gate {α : Type} (g : Bool) (x y : α) :
    x ∈ (if g then [y] else []) ↔ g = true ∧ x = y := by cases g <;> simp

theorem paths (w : Word) (n : Next) (p : Place) (k : Way) (z : List Letter) :
    (k,z) ∈ steps w n p ↔ Permits w n p k z := by
  cases k <;> simp only [steps,singleton,List.map_singleton,List.mem_append,gate,
    Bool.and_eq_true,keep_iff,free_iff,apart_iff,Permits,staying,Prod.mk.injEq,
    reduceCtorEq,true_and,false_and,and_false,false_or,or_false,and_assoc]

theorem available (w : Word) (n : Next) (p : Place) :
    Separate w n p ∨ OpenRoute w n p := by
  by_cases m : Metrical w n p
  · exact .inl (.inl m)
  simp only [Separate,OpenRoute,m,false_or,not_false_eq_true,true_and]
  cases w.last with
  | a b => cases b <;> simp <;> exact Classical.or_iff_not_imp_left.mpr (by simp)
  | _ => simp

structure Request where
  left : Left
  right : Next
  place : Place := {}
  connected : Bool := true

abbrev Trace := Word × Way

def run (q : Request) : List (Trace × List Letter) :=
  if q.connected then
    let w := form q.left
    (steps w q.right q.place).map fun (k,z) => ((w,k),words w q.right z)
  else []

def Reading (q : Request) (t : Trace) (o : List Letter) :=
  q.connected = true ∧ Inflected q.left t.1 ∧
    ∃ z, Permits t.1 q.right q.place t.2 z ∧
      o = t.1.body.map basic ++ z ++ q.right.tail.map basic

theorem checked (q : Request) (t : Trace) (o : List Letter) :
    (t,o) ∈ run q ↔ Reading q t o := by
  rcases t with ⟨w,k⟩
  cases e : q.connected with
  | false => simp [run,Reading,e]
  | true =>
    simp only [run,e,if_true,Reading,inflected,true_and,List.mem_map,Prod.exists,
      Prod.mk.injEq,paths]
    constructor
    · rintro ⟨k,z,h,⟨rfl,rfl⟩,rfl⟩
      exact ⟨rfl,z,h,rfl⟩
    · rintro ⟨rfl,z,h,rfl⟩
      exact ⟨_,z,h,⟨rfl,rfl⟩,rfl⟩

theorem progress (q : Request) : q.connected = true ↔ ∃ t o, Reading q t o := by
  constructor
  · intro h
    let w := form q.left
    have m : Inflected q.left w := (inflected ..).mpr rfl
    rcases available w q.right q.place with s | s
    · exact ⟨(w,.unchanged),_,h,m,_,⟨s,rfl⟩,rfl⟩
    · exact ⟨(w,.sandhi),_,h,m,_,⟨s,rfl⟩,rfl⟩
  · rintro ⟨_,_,h,_⟩
    exact h

def grammar : Pass Request Trace (List Letter) where
  accepts q := q.connected = true
  allows := Reading
  run := run
  checked := checked
  progress := progress

-- connects: Panini.Certified.Hiatus | Panini.Certified.Sandhi | realized | Carry the inflected word through protection, optional shortening and competing replacements to a complete two-word output.
theorem realized (q : Request) (o : List Letter) :
    o ∈ grammar.outputs q ↔
      q.connected = true ∧ ∃ w k z, Inflected q.left w ∧
        Permits w q.right q.place k z ∧
        o = w.body.map basic ++ z ++ q.right.tail.map basic := by
  rw [Pass.realizes]
  change (∃ t, Reading q t o) ↔ _
  constructor
  · rintro ⟨⟨w,k⟩,h,m,z,g,e⟩
    exact ⟨h,w,k,z,m,g,e⟩
  · rintro ⟨h,w,k,z,m,g,e⟩
    exact ⟨(w,k),h,m,z,g,e⟩

/-- There is one lexical choice, a fixed five-shape check, and no retry.
    Every connected input has between one and three whole derivations. -/
theorem bounded (q : Request) :
    (run q).length ≤ 3 ∧ (0 < (run q).length ↔ q.connected = true) := by
  refine ⟨?_,List.length_pos_iff.trans (grammar.productive q).symm⟩
  cases e : q.connected with
  | false => simp [run,e]
  | true =>
    simp only [run,e,if_true,List.length_map,steps,singleton,List.map_singleton]
    repeat' split
    all_goals simp

/-- A complete characterization in terms of the two source analyses.
    For this lexical family, only the middle shape can end in e.
    A short unmerged i on the active branch has a different history. -/
theorem scratch_retained (a : Actor) (g : Purpose) (n : Next) (p : Place) :
    (∃ w o, ((w,.unchanged),o) ∈ run
      {left := .scratching a g, right := n, place := p}) ↔
    Special a g ∧ Same p ∧ (n = .agre ∨ n = .ayam) := by
  simp only [checked,Reading,true_and,Permits,Inflected]
  constructor
  · rintro ⟨w,_,(⟨h,rfl⟩ | ⟨_,rfl⟩),_,⟨r,_⟩,_⟩
    · have v : Same p ∧ (n = .agre ∨ n = .ayam) := by
        simpa [Separate,Metrical] using r
      exact ⟨h,v⟩
    · simp [Separate,Metrical] at r
  · rintro ⟨h,s,m⟩
    exact ⟨_,_,.inl ⟨h,rfl⟩,_,⟨.inl ⟨rfl,s,m⟩,rfl⟩,rfl⟩

namespace Examples

def say (xs : List Sound) (f : Final) (n : Next) : Request :=
  {left := .given ⟨xs,f⟩,right := n}

def cited := Next.iti .quote false

def hi (n : Next) := say [.h] (.i true) n
def susloka (n : Next) := say [.s,.u,.«ś»,.l,.o,.k] (.a true) n

theorem quotation :
    grammar.outputs (susloka cited) =
      [[basic .s,basic .u,basic .«ś»,basic .l,basic .o,basic .k,basic .e,basic .t,basic .i]] ∧
    (run (susloka (.iti .quote true))).map (·.1.2) = [.unchanged] ∧
    (run (susloka (.iti .ordinary false))).map (·.1.2) = [.unchanged] ∧
    (run (susloka .idam)).map (·.1.2) = [.unchanged] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem alternatives :
    grammar.outputs (hi .idam) =
      [[basic .h,.pluta .i,basic .i,basic .d,basic .a,basic .m],
       [basic .h,ii,basic .d,basic .a,basic .m]] ∧
    (run (hi cited)).map (·.1.2) = [.unchanged,.sandhi] ∧
    (run (hi .agre)).map (·.1.2) = [.unchanged,.short,.sandhi] ∧
    grammar.outputs (say [.a,.g,.n] (.dual true) cited) =
      [[basic .a,basic .g,basic .n,.pluta .i,basic .i,basic .t,basic .i]] ∧
    run {hi cited with connected := false} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def bird (n : Next) : Request :=
  {left := .scratching .bird .livelihood,right := n,place := ⟨some 4,some 4⟩}

theorem atQuarter :
    grammar.outputs (bird .agre) =
      [[basic .a,basic .p,basic .a,basic .s,basic .k,basic .i,basic .r,basic .a,
        basic .t,basic .e,basic .a,basic .g,basic .r,basic .e]] ∧
    (run {bird .agre with place.y := some 5}).map (·.1.2) = [.sandhi] ∧
    (run (bird .ayam)).map (·.1.2) = [.unchanged] ∧
    (run (bird .ayasmayam)).map (·.1.2) = [.sandhi] ∧
    (run {bird .agre with left := .scratching .other .livelihood}).map (·.1.2) =
      [.short,.sandhi] ∧
    grammar.outputs {bird .agre with left := .scratching .bird .other} =
      [[basic .a,basic .p,basic .a,basic .k,basic .i,basic .r,basic .a,basic .t,
        basic .i,basic .a,basic .g,basic .r,basic .e],
       [basic .a,basic .p,basic .a,basic .k,basic .i,basic .r,basic .a,basic .t,
        basic .y,basic .a,basic .g,basic .r,basic .e]] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Examples
end Panini.Whole.VerseJoin
