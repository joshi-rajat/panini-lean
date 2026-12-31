import Panini.Whole.GerundStem
import Panini.Certified.Hiatus
import Panini.Certified.Consonants
import Panini.Certified.ConsonantChoice

/-!
# From dadhi + atra to the new contact in daddhyatra

Window: left context, a or ā, one voiced aspirated stop, final short i or u,
then a and right context. The analysed boundary is a pada end, with ordinary
unprotected vowels in non-Vedic speech. We take the marked sounds on the
right, obligatory-compound status, connectedness and doubling tradition
from upstream. The tradition concerns 8.4 alone. The Kāśikā on 6.1.127
explains the name Śākalya there as honorific, with both readings available
outside the specified exclusions. A gap is outside this connected pass.

* Kāśikā 6.1.77 and 127, including dadhi and madhu before atra
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.127.htm
* Kāśikā and Nyāsa 8.4.47, especially the derivation dh dh y → d dh y
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.47.htm
* Kāśikā 8.4.51–53 on the two effective vetoes and the new jaś contact
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.51.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.52.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.53.htm

We track this one stop through 8.4.53. Context outside the window is
retained verbatim. The ordinary 8.4.47 reading excludes supplementary
proposals for copying the glide. No analysis of lexical availability
at all five places, accents, recitation variants or subsequent loss.
-/

namespace Panini.Whole.CopyStop
open Batch Certified
open B126 (Phone Form)
open B200 (Place Doubling stop)
open GerundStem (write)

structure Host where
  front : Form
  long : Bool := false
  place : Place
  rest : Form
  view : Doubling := .unrestricted

def Host.vowel (h : Host) : Phone := if h.long then .aa else .p .a
def Host.aspirate (h : Host) := stop h.place true true
def Host.plain (h : Host) := stop h.place true false

inductive High where | i | u
inductive Reading where | glide | hiatus
  deriving DecidableEq
inductive Next where | i | u | y | v
  deriving DecidableEq

def Next.sound : Next → Sound
  | .i => .i
  | .u => .u
  | .y => .y
  | .v => .v

def exposed : High → Reading → Next
  | .i, .glide => .y
  | .u, .glide => .v
  | .i, .hiatus => .i
  | .u, .hiatus => .u

structure Input where
  host : Host
  finalVowel : High
  connected : Bool := true
  markers : List Sound := []
  compulsory : Bool := false

structure Site where
  host : Host
  next : Next

def site (x : Input) (r : Reading) : Site := ⟨x.host,exposed x.finalVowel r⟩

def HiatusOK (x : Input) := Sound.s ∉ x.markers ∧ x.compulsory = false

instance (x : Input) : Decidable (HiatusOK x) := by unfold HiatusOK; infer_instance

def Opening (x : Input) (r : Reading) :=
  x.connected = true ∧ (r = .glide ∨ HiatusOK x)

open Sandhi in
def junction (x : Input) : Window :=
  ⟨basic (site x .hiatus).next.sound,basic .a,x.connected,
    [basic (site x .glide).next.sound,basic .a]⟩

open Hiatus in
def separate (x : Input) : Sakala :=
  {s := {c := {hold (lit (site x .hiatus).next.sound) (lit .a) with
     connected := x.connected}},rightMarkers := x.markers,fixedCompound := x.compulsory}

def grant (x : Input) : Reading → Bool
  | .glide => Sandhi.beforeVowel Sandhi.yan (junction x)
  | .hiatus => Hiatus.different (separate x)

-- connects: Panini.Certified.Sandhi | Panini.Certified.Hiatus | grant_iff | Both positions of the glide proposal must match the actual boundary. Only an eligible preservation of the original vowel can feed the other branch.
theorem grant_iff (x : Input) (r : Reading) : grant x r = true ↔ Opening x r := by
  cases r with
  | glide =>
    rw [grant,Sandhi.exactGlide.iff_spec]
    have pair : Sandhi.MapsTo (junction x) Sandhi.yanRows := by
      cases x with
      | mk h v c m b =>
        cases v
        · exact ⟨.i,[Sandhi.basic .y],rfl,by decide,rfl⟩
        · exact ⟨.u,[Sandhi.basic .v],rfl,by decide,rfl⟩
    have ac : Sandhi.Ac (junction x).y := .inl (.head _)
    simp [Sandhi.BeforeVowel,pair,ac,Opening]
    rfl
  | hiatus =>
    rw [grant,Hiatus.exactDifferent.iff_spec]
    constructor
    · exact fun h => ⟨h.1.1.1,.inr ⟨h.2.2.2.1,h.2.2.2.2.1⟩⟩
    rintro ⟨c,(_|⟨m,b⟩)⟩
    · contradiction
    cases x with
    | mk h v conn marks fixed =>
      cases v <;>
        refine ⟨⟨⟨c,⟨_,rfl,?_⟩,⟨_,rfl,?_⟩,rfl⟩,rfl,.inl ⟨rfl,rfl⟩⟩,?_,?_,m,b,
          .inl ⟨_,rfl,rfl,rfl,rfl,rfl⟩⟩ <;>
        simp [Hiatus.Ik,Hiatus.Same,Hiatus.base,separate,Hiatus.hold,Hiatus.lit,
          site,exposed,Next.sound,Phone.radical]

def start : Pass Input Reading Site where
  accepts x := x.connected = true
  allows x r s := Opening x r ∧ s = site x r
  run x := ([Reading.glide,.hiatus].filter (grant x)).map fun r => (r,site x r)
  checked := by
    intro x r s
    simp only [List.mem_map,List.mem_filter,grant_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨_,⟨_,h⟩,rfl,rfl⟩
      exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨r,⟨by cases r <;> simp,h⟩,rfl,rfl⟩
  progress := by
    intro x
    exact ⟨fun c => ⟨.glide,_,⟨c,.inl rfl⟩,rfl⟩,fun ⟨_,_,h,_⟩ => h.1⟩

/-! The next two adjacent sounds suffice for the direct trigger and the
three-member test. Even on the glide branch the second one is a vowel. -/

def Cluster (s : Site) := s.next = .y ∨ s.next = .v

instance (s : Site) : Decidable (Cluster s) := by unfold Cluster; infer_instance

def Free (h : Host) :=
  h.view ≠ .sakalya ∧ ¬(h.view = .teachers ∧ h.long = true)

instance (h : Host) : Decidable (Free h) := by unfold Free; infer_instance

def request (s : Site) (twice : Bool) : Consonants.CopySite :=
  let token := (s.host.aspirate,false)
  {left := [some s.host.vowel.radical],sound := token.1,
   right := [some s.next.sound,some .a],teacher := s.host.view,
   quantity := if s.host.vowel.long then .long else .short,
   replacement := if twice then [token,token] else [token]}

open Consonants in
theorem direct_iff (s : Site) (b : Bool) : Direct (request s b) ↔ Cluster s := by
  have ok : Copyable (request s b).sound := by
    change Copyable (stop s.host.place true true)
    cases s.host.place <;> decide
  have base : s.host.vowel.radical = .a := by
    cases h : s.host.long <;> simp [Host.vowel,h,Phone.radical]
  rw [Direct,and_iff_right ok]
  cases n : s.next <;> simp [request,base,Cluster,n,Next.sound,Vowel]

open Consonants in
theorem all_iff (s : Site) (b : Bool) :
    Block .all (request s b) ↔ s.host.view = .sakalya ∧ Cluster s := by
  rw [Block,direct_iff]
  have no : ¬ RH (request s b) := by simp [RH,request]
  simp only [no,false_or]
  rfl

open Consonants in
theorem long_iff (s : Site) (b : Bool) :
    Block .long (request s b) ↔ Cluster s ∧ s.host.view = .teachers ∧ s.host.long = true := by
  rw [Block,direct_iff]
  have v : s.host.vowel.long = s.host.long := by
    unfold Host.vowel
    cases s.host.long <;> rfl
  cases h : s.host.long <;> simp [request,v,h]

open Consonants in
theorem unblocked (s : Site) (b : Bool) (h : Cluster s) :
    (∀ k, ¬ Block k (request s b)) ↔ Free s.host := by
  constructor
  · intro a
    exact ⟨fun e => a .all ((all_iff ..).mpr ⟨e,h⟩),
      fun e => a .long ((long_iff ..).mpr ⟨h,e⟩)⟩
  · intro a k
    cases k with
    | all => exact fun e => a.1 ((all_iff ..).mp e).1
    | long => exact fun e => a.2 ((long_iff ..).mp e).2
    | putra => simp [Block,request]
    | sar => simp [Block,RH,request]
    | triple => simp [Block,request,Consonant,Vowel]

open Consonants in
theorem offer_iff (s : Site) (b : Bool) :
    offer directSite (request s b) = true ↔ Cluster s ∧ Free s.host := by
  rw [exactBeforeNonvowel.iff_spec,Double,direct_iff]
  apply and_congr_right
  intro h
  rw [unblocked s b h]
  exact and_iff_left (by cases b <;> first | exact .inl rfl | exact .inr rfl)

open Consonants in
def options (s : Site) : List Bool :=
  let q := request s false
  if keepOne .all q || keepOne .long q then [false]
  else if offer directSite q then
    [false,true].filter fun b => offer directSite (request s b)
  else [false]

open Consonants in
theorem options_eq (s : Site) :
    options s = if Cluster s ∧ Free s.host then [false,true] else [false] := by
    have a : keepOne .all (request s false) = true ↔
        s.host.view = .sakalya ∧ Cluster s := by
      rw [exactSakalya.iff_spec,Single,all_iff,and_iff_left (show
        (request s false).replacement = [(request s false).token] from rfl)]
    have l : keepOne .long (request s false) = true ↔
        Cluster s ∧ s.host.view = .teachers ∧ s.host.long = true := by
      rw [exactLong.iff_spec,Single,long_iff,and_iff_left (show
        (request s false).replacement = [(request s false).token] from rfl)]
    by_cases h : Cluster s ∧ Free s.host
    · have na : ¬(s.host.view = .sakalya ∧ Cluster s) := fun z => h.2.1 z.1
      have nl : ¬(Cluster s ∧ s.host.view = .teachers ∧ s.host.long = true) :=
        fun z => h.2.2 z.2
      have yes (b : Bool) : offer directSite (request s b) = true := (offer_iff ..).mpr h
      simp [options,Bool.or_eq_true,a,l,na,nl,List.filter_cons,yes,h.1,h.2]
      simpa [Free] using h.2
    · simp [options,offer_iff,h]

structure Span where
  source : Site
  stops : List Sound

def materialize (s : Site) (b : Bool) : Span :=
  ⟨s,(request s b).replacement.map Prod.fst⟩

def copy : Pass Site Bool Span where
  accepts _ := True
  allows s b t := (b = false ∨ Cluster s ∧ Free s.host) ∧ t = materialize s b
  run s := (options s).map fun b => (b,materialize s b)
  checked := by
    intro s b t
    have ok : b ∈ options s ↔ b = false ∨ Cluster s ∧ Free s.host := by
      rw [options_eq]
      split
      · rename_i h
        cases b <;> simp [h.1,h.2]
      · rename_i h
        cases b <;> simp [h]
    simp only [List.mem_map,Prod.mk.injEq]
    constructor
    · rintro ⟨_,h,rfl,rfl⟩
      exact ⟨ok.mp h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨b,ok.mpr h,rfl,rfl⟩
  progress := fun _ => iff_of_true trivial ⟨false,_,.inl rfl,rfl⟩

/-! Every stop reads its actual right context at the entry to 8.4.53.
Identity is a fallback only if no possible substitute is prescribed. -/

open ConsonantChoice in
def contact (x : Sound) (xs : List Sound) (z : Sound) : Contact :=
  {x,right := xs,padaEnd := false,out := z}

open ConsonantChoice in
def move (x : Sound) (xs : List Sound) :=
  let z := (voice x).getD x
  if beforeVoiced (contact x xs z) then z else x

open ConsonantChoice in
def Realizes (x : Sound) (xs : List Sound) (z : Sound) :=
  BeforeVoicedSpec (contact x xs z) ∨
  (z = x ∧ ∀ w, ¬BeforeVoicedSpec (contact x xs w))

open ConsonantChoice in
theorem move_iff (x : Sound) (xs : List Sound) (z : Sound) :
    move x xs = z ↔ Realizes x xs z := by
  have one (w : Sound) (h : BeforeVoicedSpec (contact x xs w)) :
      (voice x).getD x = w := by
    rw [(voice_iff x w).mpr h.2]
    rfl
  simp only [move,Realizes]
  split
  · rename_i hit
    have h := (exactBeforeVoiced.iff_spec _).mp hit
    constructor
    · rintro rfl
      exact .inl h
    · rintro (m|⟨_,m⟩)
      · exact one _ m
      · exact (m _ h).elim
  · rename_i h
    have no (w : Sound) (a : BeforeVoicedSpec (contact x xs w)) : False :=
      h (by rw [one w a]; exact (exactBeforeVoiced.iff_spec _).mpr a)
    exact ⟨fun e => .inr ⟨e.symm,no⟩,fun e => ((e.resolve_left (no z)).1).symm⟩

def adjust (next : Next) : List Sound → List Sound
  | [] => []
  | x :: xs => move x (xs ++ [next.sound,.a]) :: adjust next xs

def Spoken (next : Next) : List Sound → List Sound → Prop
  | [], ys => ys = []
  | x :: xs, ys => ∃ z zs, ys = z :: zs ∧
      Realizes x (xs ++ [next.sound,.a]) z ∧ Spoken next xs zs

theorem adjust_iff (n : Next) (xs ys : List Sound) :
    adjust n xs = ys ↔ Spoken n xs ys := by
  induction xs generalizing ys with
  | nil => exact eq_comm
  | cons x xs ih =>
    simp only [adjust,Spoken,← move_iff,← ih]
    constructor
    · rintro rfl
      exact ⟨_,_,rfl,rfl,rfl⟩
    · rintro ⟨_,_,rfl,rfl,rfl⟩
      rfl

def surround (s : Site) (xs : List Sound) : Form :=
  s.host.front ++ [s.host.vowel] ++ xs.map Phone.p ++
    [.p s.next.sound,.p .a] ++ s.host.rest

def finish : Pass Span (List Sound) Form where
  accepts _ := True
  allows t ys o := Spoken t.source.next t.stops ys ∧ o = surround t.source ys
  run t :=
    let ys := adjust t.source.next t.stops
    [(ys,surround t.source ys)]
  checked := by
    intro t ys o
    simp only [List.mem_singleton,Prod.mk.injEq,← adjust_iff]
    rw [eq_comm (a := ys)]
    exact and_congr_right fun e => by rw [e]
  progress := fun _ => iff_of_true trivial ⟨_,_,(adjust_iff ..).mp rfl,rfl⟩

def lastTwo := copy.chain finish (by intro _ _ _ _; trivial)
def grammar := start.chain lastTwo (by intro _ _ _ _; trivial)

theorem singleton (h : Host) (n : Next) :
    move h.aspirate [n.sound,.a] = h.aspirate := by
  apply (move_iff ..).mpr
  refine .inr ⟨rfl,fun z p => ?_⟩
  have e := p.1
  cases n <;> simp [contact,Next.sound] at e

theorem first_of_two (h : Host) (n : Next) :
    move h.aspirate [h.aspirate,n.sound,.a] = h.plain := by
  apply (move_iff ..).mpr
  refine .inl ⟨⟨h.aspirate,[n.sound,.a],rfl,?_⟩,?_⟩
  · unfold Host.aspirate
    cases h.place <;> decide
  · change ConsonantChoice.Voice (stop h.place true true) (stop h.place true false)
    cases h.place <;> simp [stop,ConsonantChoice.Voice]

def result (h : Host) (b : Bool) :=
  if b then [h.plain,h.aspirate] else [h.aspirate]

-- connects: Panini.Certified.Consonants | Panini.Certified.ConsonantChoice | changed | Read the replacement list from the copying site. The new stop contact alone removes aspiration from the first member while the last still faces a vowel or glide.
theorem changed (s : Site) (b : Bool) :
    adjust s.next (materialize s b).stops = result s.host b := by
  cases b
  · change adjust s.next [s.host.aspirate] = [s.host.aspirate]
    simp [adjust,singleton]
  · change adjust s.next [s.host.aspirate,s.host.aspirate] = [s.host.plain,s.host.aspirate]
    simp [adjust,singleton,first_of_two]

def form (x : Input) (r : Reading) (b : Bool) :=
  surround (site x r) (result x.host b)

theorem exposed_iff (x : Input) (r : Reading) :
    Cluster (site x r) ↔ r = .glide := by
  cases r <;> cases h : x.finalVowel <;> simp [Cluster,site,h,exposed]

theorem lastTwo_eq (s : Site) :
    lastTwo.outputs s = (options s).map fun b => surround s (result s.host b) := by
  rw [lastTwo,Pass.outputs_chain]
  have go (b : Bool) : finish.outputs (materialize s b) = [surround s (result s.host b)] := by
    change [surround s (adjust s.next (materialize s b).stops)] = _
    rw [changed]
  change (((options s).map fun b => (b,materialize s b)).map Prod.snd).flatMap _ = _
  simp [List.flatMap_map,Function.comp_def,go]
  induction options s <;> simp [*]

/-- The two optional decisions do not form a Cartesian product. Only
the glide path can have a second stop. -/
theorem enumeration (x : Input) : grammar.outputs x =
    if x.connected then
      [form x .glide false] ++ (if Free x.host then [form x .glide true] else []) ++
        (if HiatusOK x then [form x .hiatus false] else [])
    else [] := by
  rw [grammar,Pass.outputs_chain]
  have g : lastTwo.outputs (site x .glide) =
      [form x .glide false] ++ (if Free x.host then [form x .glide true] else []) := by
    by_cases h : Free x.host <;>
      simp [lastTwo_eq,options_eq,exposed_iff,show (site x .glide).host = x.host from rfl,h,form]
  have a : lastTwo.outputs (site x .hiatus) = [form x .hiatus false] := by
    simp [lastTwo_eq,options_eq,exposed_iff,form]
    rfl
  change ((([Reading.glide,.hiatus].filter (grant x)).map
    fun r => (r,site x r)).map Prod.snd).flatMap _ = _
  cases c : x.connected <;> by_cases h : HiatusOK x <;>
    simp [List.filter_cons,grant_iff,Opening,c,h,g,a]

/-- A criterion on full unaccented phone strings. No execution traces
or local test results are required in the statement. -/
def Surface (x : Input) (out : Form) :=
  x.connected = true ∧
    (out = form x .glide false ∨
      (Free x.host ∧ out = form x .glide true) ∨
      (HiatusOK x ∧ out = form x .hiatus false))

-- connects: Panini.Certified.Consonants | Panini.Certified.ConsonantChoice | complete | Precisely the permitted joined readings survive. A barred copy leaves the single aspirate and a licensed copy yields a plain stop followed by its aspirate.
theorem complete (x : Input) (out : Form) :
    out ∈ grammar.outputs x ↔ Surface x out := by
  rw [enumeration]
  cases c : x.connected <;> by_cases f : Free x.host <;> by_cases a : HiatusOK x <;>
    simp [Surface,c,f,a,or_assoc]

theorem progress (x : Input) (h : x.connected = true) :
    form x .glide false ∈ grammar.outputs x :=
  (complete ..).mpr ⟨h,.inl rfl⟩

/-- The new contact is observable from the output alone, regardless
of repeated letters in the surrounding material. -/
theorem copy_iff (x : Input) :
    form x .glide true ∈ grammar.outputs x ↔ x.connected = true ∧ Free x.host := by
  have ne (r : Reading) : form x .glide true ≠ form x r false := by
    intro e
    have k := congrArg List.length e
    simp [form,surround,site,result] at k
  simp [complete,Surface,ne]

/-- Three finite passes. The only recursive contact scan consumes one
stop each time, at most two on every reachable span. -/
theorem bounded (x : Input) :
    (grammar.run x).length ≤ 3 ∧
    ∀ s b t, (b,t) ∈ copy.run s → t.stops.length ≤ 2 := by
  constructor
  · have eq : (grammar.outputs x).length = (grammar.run x).length :=
      List.length_map _
    rw [← eq,enumeration]
    repeat' split
    all_goals simp
  · intro s b t h
    obtain ⟨_,rfl⟩ := (copy.checked s b t).mp h
    cases b <;> simp [materialize,request]

def dadhi : Input :=
  {host := {front := [.p .d],place := .dental,rest := [.p .t,.p .r,.p .a]},
   finalVowel := .i}

def madhu : Input :=
  {dadhi with host := {dadhi.host with front := [.p .m]},finalVowel := .u}

def words (x : Input) := (grammar.outputs x).map write

theorem readings :
    words dadhi = ["dadhyatra","daddhyatra","dadhiatra"] ∧
    words madhu = ["madhvatra","maddhvatra","madhuatra"] := ⟨rfl,rfl⟩

theorem controls :
    words {dadhi with host := {dadhi.host with view := .sakalya}} =
      ["dadhyatra","dadhiatra"] ∧
    words {dadhi with markers := [.s]} = ["dadhyatra","daddhyatra"] ∧
    words {madhu with connected := false} = [] ∧
    "dadhdhyatra" ∉ words dadhi ∧ "daddhiatra" ∉ words dadhi :=
  ⟨rfl,rfl,rfl,by decide,by decide⟩

/-- Synthetic minimal pair to isolate the long-vowel prohibition. -/
theorem long_control :
    words {madhu with host := {madhu.host with view := .teachers}} =
      ["madhvatra","maddhvatra","madhuatra"] ∧
    words {madhu with host := {madhu.host with view := .teachers,long := true}} =
      ["mādhvatra","mādhuatra"] := ⟨rfl,rfl⟩

end Panini.Whole.CopyStop
