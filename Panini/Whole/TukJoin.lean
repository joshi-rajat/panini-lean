import Panini.Whole.GerundStem
import Panini.Certified.ConsonantChoice
import Panini.Certified.Consonants

/-!
# The contact made by tuk

One analyzed junction in ordinary speech. The last phone on the left and the
onset on the right have timestamps in the clock of Person.Contact. Word
division, lexical identity and interpretation are upstream analyses. Ordinary
hosts include unmarked ā and mā. The two marked particles generate their own
audible left material. We use the vowel visible to tuk and assume it is also
the actual vowel here, excluding any earlier invisible joint substitute.

Only vowel + ch in saṃhitā is in the domain. Rejection elsewhere says nothing
about other sandhi. The augment attaches to the left. At a pada seam its t
first becomes d, then j before ch and finally c. Internally t gives c directly.
We follow just these changes through khari ca. No Vedic viśvajana supplement,
accent, pluta, optional doubling, later loss or editing of the surrounding
material is included. The unit of exact output is the unaccented phone list.

Kāśikā on paraḥ saṃnikarṣaḥ, numbered 1.4.109 in this project
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.108.htm
Kāśikā on 6.1.72–76, especially icchati, hrīcchati, kuṭī + chāyā
and the explicitly marked particles, and on 8.4.40 and 55
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
For the seam order jaś, ścu, car compare the derivation of lakṣmīcchāyā
https://sde.uoc.ac.in/sites/default/files/sde_videos/sanskrit.pdf#page=51
-/

namespace Panini.Whole.TukJoin
open Batch Certified
open B126 (Phone Form)
open Sandhi (Letter basic Short Long)
open GerundStem (Edge write)

inductive Role where
  | slight | action | exclusive | inclusive

inductive Host where
  | plain (edge : Edge)
  | ang (role : Role)
  | mang

def Host.edge : Host → Edge
  | .plain e => e
  | .ang _ => ⟨[],.aa⟩
  | .mang => ⟨[.p .m],.aa⟩

def Host.entry : Host → Sandhi.Entry
  | .plain _ => .other
  | .ang _ => .ang
  | .mang => .mang

def Host.use : Host → Sandhi.Use
  | .plain _ => .other
  | .ang .slight => .slight
  | .ang .action => .action
  | .ang .exclusive => .exclusiveLimit
  | .ang .inclusive => .inclusiveLimit
  | .mang => .prohibition

def Marked : Host → Prop
  | .plain _ => False
  | _ => True

structure Site where
  host : Host
  onset : Sound
  rest : Form
  seam : Bool
  scale : Nat
  start : Nat
  duration : Nat
  next : Nat

def vowel (s : Site) := Letter.ordinary s.host.edge.last

/-- A half mātrā takes scale + 1 ticks. Only these two successive events
are inspected. The second duration is immaterial. -/
def timing (s : Site) : Person.Contact :=
  ⟨s.scale,[⟨write [s.host.edge.last],s.start,s.duration⟩,
    ⟨write [.p s.onset],s.next,1⟩],0⟩

def Touch (s : Site) :=
  s.start + s.duration + (s.scale + 1) = s.next ∧ s.onset = .ch

def Domain (s : Site) := Touch s ∧ (Short (vowel s) ∨ Long (vowel s))
def Optional (s : Site) := Long (vowel s) ∧ s.seam = true ∧ ¬Marked s.host

theorem close_iff (s : Site) :
    Person.closeRun (timing s) = true ↔ s.start + s.duration + (s.scale + 1) = s.next := by
  rw [Person.exactContact.iff_spec]
  constructor
  · rintro ⟨pre,a,b,tail,h,e,k⟩
    simp [timing] at h
    subst pre
    simp [timing] at e
    rcases e with ⟨rfl,rfl,rfl⟩
    dsimp [timing] at k
    omega
  · intro h
    refine ⟨[],⟨write [s.host.edge.last],s.start,s.duration⟩,
      ⟨write [.p s.onset],s.next,1⟩,[],rfl,rfl,?_⟩
    dsimp [timing]
    omega

def offer (s : Site) (add : Bool) : Sandhi.Tuk :=
  let y := basic s.onset
  let out := if add then [vowel s,basic .t,y] else [vowel s,y]
  ⟨⟨vowel s,y,Person.closeRun (timing s),out⟩,s.seam,s.host.entry,s.host.use⟩

theorem named_iff (s : Site) (b : Bool) :
    Sandhi.Special (offer s b) ↔ Marked s.host := by
  simp only [Sandhi.Special,offer,vowel]
  cases s.host with
  | ang r => cases r <;> simp [Host.edge,Host.entry,Host.use,Marked,Sandhi.aa]
  | _ => simp [Host.edge,Host.entry,Host.use,Marked,Sandhi.aa]

theorem marked_long (s : Site) (h : Marked s.host) : Long (vowel s) := by
  have hv := ((named_iff s true).mpr h).1
  change vowel s = Sandhi.aa at hv
  rw [hv]
  exact .head _

theorem disjoint (v : Letter) : Short v → ¬Long v := by
  simp only [Short,List.mem_cons,List.not_mem_nil,or_false]
  rintro (rfl|rfl|rfl|rfl|rfl) <;> decide

-- connects: Panini.Certified.Person | Panini.Certified.Sandhi | tests | Measure the interval of the two actual sounds and compare the compulsory proposals and the optional absence of t at their own site.
theorem tests (s : Site) :
    (Sandhi.tukShort (offer s true).site = true ↔ Touch s ∧ Short (vowel s)) ∧
    (Sandhi.specialT (offer s true) = true ↔ Touch s ∧ Marked s.host) ∧
    (Sandhi.longT (offer s true).site = true ↔ Touch s ∧ Long (vowel s)) ∧
    (Sandhi.finalT (offer s false) = true ↔ Touch s ∧ Optional s) := by
  have m : Marked s.host → vowel s = Sandhi.aa :=
    fun h => ((named_iff s true).mpr h).1
  simp only [Sandhi.exactShort.iff_spec,Sandhi.exactSpecial.iff_spec,
    Sandhi.exactLong.iff_spec,Sandhi.exactFinal.iff_spec,Sandhi.TukShort,
    Sandhi.SpecialT,Sandhi.LongT,Sandhi.FinalT,named_iff]
  by_cases h : Marked s.host
  · simp [offer,close_iff,Touch,Optional,basic,h,m h,and_assoc,and_left_comm,and_comm]
  · simp [offer,close_iff,Touch,Optional,basic,h,and_assoc,and_left_comm,and_comm]

inductive Reason where
  | short | particle | long | spared
  deriving DecidableEq

def takes : Reason → Bool
  | .spared => false
  | _ => true

def Ground (s : Site) : Reason → Prop
  | .short => Touch s ∧ Short (vowel s)
  | .particle => Touch s ∧ Marked s.host
  | .long => Touch s ∧ Long (vowel s) ∧ ¬Marked s.host
  | .spared => Touch s ∧ Optional s

/-- The more specific particle rule absorbs the long proposal. Where 76
applies the positive result of 75 is retained once. -/
def choices (s : Site) : List Reason :=
  let q := offer s true
  if Sandhi.specialT q then [.particle]
  else if Sandhi.tukShort q.site then [.short]
  else if Sandhi.longT q.site then
    if Sandhi.finalT (offer s false) then [.long,.spared] else [.long]
  else []

theorem choices_iff (s : Site) (r : Reason) : r ∈ choices s ↔ Ground s r := by
  obtain ⟨a,b,c,d⟩ := tests s
  by_cases t : Touch s
  · by_cases n : Marked s.host
    · have u : ¬Short (vowel s) := fun h => disjoint _ h (marked_long s n)
      cases r <;> simp [choices,a,b,Ground,t,n,u,Optional]
    by_cases h : Short (vowel s)
    · cases r <;> simp [choices,a,b,Ground,t,n,h,disjoint _ h,Optional]
    by_cases l : Long (vowel s)
    · cases e : s.seam <;> cases r <;> simp [choices,a,b,c,d,Ground,t,n,h,l,Optional,e]
    · cases r <;> simp [choices,a,b,c,Ground,t,n,h,l,Optional]
  · cases r <;> simp [choices,a,b,c,Ground,t]

theorem reasons (s : Site) (b : Bool) :
    (∃ r, Ground s r ∧ takes r = b) ↔ Domain s ∧ (b = true ∨ Optional s) := by
  constructor
  · rintro ⟨r,h,rfl⟩
    cases r with
    | short => exact ⟨⟨h.1,.inl h.2⟩,.inl rfl⟩
    | particle => exact ⟨⟨h.1,.inr (marked_long s h.2)⟩,.inl rfl⟩
    | long => exact ⟨⟨h.1,.inr h.2.1⟩,.inl rfl⟩
    | spared => exact ⟨⟨h.1,.inr h.2.1⟩,.inr h.2⟩
  · rintro ⟨⟨t,h⟩,e⟩
    cases b with
    | false => exact ⟨.spared,⟨t,e.resolve_left Bool.false_ne_true⟩,rfl⟩
    | true =>
      rcases h with a|l
      · exact ⟨.short,⟨t,a⟩,rfl⟩
      by_cases n : Marked s.host
      · exact ⟨.particle,⟨t,n⟩,rfl⟩
      · exact ⟨.long,⟨t,l,n⟩,rfl⟩

/-- The onset in a licensed intermediate is always ch. The only new
consonant available for the next pass is the t on the left. -/
structure Mid where
  left : Form
  inserted : Bool
  seam : Bool
  rest : Form
  deriving DecidableEq

def mid (s : Site) (b : Bool) : Mid :=
  ⟨s.host.edge.value,b,s.seam,s.rest⟩

def raw (m : Mid) : Form :=
  m.left ++ (if m.inserted then [.p .t] else []) ++ .p .ch :: m.rest

def insert : Pass Site Reason Mid where
  accepts := Domain
  allows s r m := Ground s r ∧ m = mid s (takes r)
  run s := (choices s).map fun r => (r,mid s (takes r))
  checked := by
    intro s r m
    simp only [List.mem_map,Prod.mk.injEq,choices_iff]
    constructor
    · rintro ⟨_,g,rfl,rfl⟩
      exact ⟨g,rfl⟩
    · rintro ⟨g,rfl⟩
      exact ⟨r,g,rfl,rfl⟩
  progress := by
    intro s
    constructor
    · intro h
      obtain ⟨r,g,_⟩ := (reasons s true).mpr ⟨h,.inl rfl⟩
      exact ⟨r,_,g,rfl⟩
    · rintro ⟨r,_,g,_⟩
      exact ((reasons s _).mp ⟨r,g,rfl⟩).1

/-! ## The changed contact in the tripādī -/

structure Trail where
  dental : Sound
  palatal : Sound
  hard : Sound
  deriving DecidableEq

def facing (seam : Bool) (x dest : Sound) : ConsonantChoice.Contact :=
  {x,right := [.ch],padaEnd := seam,out := dest}

def adjacent (seam : Bool) (x dest : Sound) : Consonants.Contact :=
  ⟨x,.ch,false,if seam then .pada .other else .internal,false,dest⟩

def Steps (seam : Bool) (t : Trail) :=
  (ConsonantChoice.FinalVoicedSpec (facing seam .t t.dental) ∨
    (seam = false ∧ t.dental = .t)) ∧
  Consonants.palSpec (adjacent seam t.dental t.palatal) ∧
  ConsonantChoice.HardContactSpec (facing seam t.palatal t.hard)

def move (seam : Bool) : Trail :=
  let dent := if ConsonantChoice.finalVoiced (facing seam .t .d) then Sound.d else .t
  let pal := if Consonants.runPal (adjacent seam dent .j) then Sound.j
    else if Consonants.runPal (adjacent seam dent .c) then .c else dent
  let hard := if ConsonantChoice.hardContact (facing seam pal .c) then Sound.c else pal
  ⟨dent,pal,hard⟩

def standard (seam : Bool) : Trail := if seam then ⟨.d,.j,.c⟩ else ⟨.t,.c,.c⟩

-- connects: Panini.Certified.ConsonantChoice | Panini.Certified.Consonants | route | Final voicing changes the input to palatalization. The hard-contact operation consumes its actual palatal output.
theorem route (b : Bool) : move b = standard b := by
  cases b <;> simp [move,standard,ConsonantChoice.exactFinalVoiced.iff_spec,
    Consonants.exactPalatal.iff_spec,ConsonantChoice.exactHard.iff_spec,
    facing,adjacent,ConsonantChoice.FinalVoicedSpec,ConsonantChoice.Voice,
    Consonants.palSpec,Consonants.veto44,Consonants.matchesRow,List.zip,
    ConsonantChoice.HardContactSpec,ConsonantChoice.Car]

theorem steps_iff (b : Bool) (t : Trail) : Steps b t ↔ t = move b := by
  rw [route]
  cases t with
  | mk dent pal hard =>
    have v : (ConsonantChoice.FinalVoicedSpec (facing b .t dent) ∨
        (b = false ∧ dent = .t)) ↔ dent = (standard b).dental := by
      cases b <;> simp [facing,standard,ConsonantChoice.FinalVoicedSpec,ConsonantChoice.Voice]
    simp only [Steps,v]
    constructor
    · rintro ⟨rfl,h,k⟩
      cases b <;>
        simp [standard,adjacent,Consonants.palSpec,Consonants.veto44,
          Consonants.matchesRow,List.zip] at h <;> subst pal <;>
        simp [facing,ConsonantChoice.HardContactSpec,ConsonantChoice.Car] at k <;>
        subst hard <;> rfl
    · intro e
      cases b <;> simp [standard] at e <;> rcases e with ⟨rfl,rfl,rfl⟩ <;>
        simp [standard,adjacent,Consonants.palSpec,Consonants.veto44,
          Consonants.matchesRow,List.zip,facing,ConsonantChoice.HardContactSpec,
          ConsonantChoice.Car]

def record (m : Mid) : Option Trail := if m.inserted then some (move m.seam) else none

def print (m : Mid) (t : Option Trail) : Form :=
  m.left ++ (t.toList.map fun h => Phone.p h.hard) ++ .p .ch :: m.rest

def History (m : Mid) : Option Trail → Prop
  | none => m.inserted = false
  | some t => m.inserted = true ∧ Steps m.seam t

theorem history_iff (m : Mid) (t : Option Trail) : History m t ↔ t = record m := by
  cases t <;> cases e : m.inserted <;> simp [History,record,e,steps_iff]

def resolve : Pass Mid (Option Trail) Form where
  accepts _ := True
  allows m t y := History m t ∧ y = print m t
  run m := [(record m,print m (record m))]
  checked := by
    intro m t y
    simp only [List.mem_singleton,Prod.mk.injEq,history_iff]
    exact and_congr_right fun e => by rw [e]
  progress := by
    intro m
    exact iff_of_true trivial ⟨_,_,(history_iff m _).mpr rfl,rfl⟩

def joined := insert.chain resolve (by intro _ _ _ _; exact True.intro)

def span (s : Site) (b : Bool) : Form :=
  s.host.edge.value ++ (if b then [.p .c] else []) ++ .p .ch :: s.rest

theorem printed (s : Site) (b : Bool) :
    print (mid s b) (record (mid s b)) = span s b := by
  cases b <;> cases e : s.seam <;> simp [print,mid,record,span,e,route,standard]

theorem trace_iff (s : Site) (r : Reason) (m : Mid) (t : Option Trail) (y : Form) :
    ((r,m,t),y) ∈ joined.run s ↔
      Ground s r ∧ m = mid s (takes r) ∧ History m t ∧ y = span s (takes r) := by
  rw [joined.checked]
  change (Ground s r ∧ m = mid s (takes r)) ∧ (History m t ∧ y = print m t) ↔ _
  rw [and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro e
  apply and_congr_right
  intro h
  rw [(history_iff m t).mp h,e,printed]

-- connects: Panini.Certified.Sandhi | Panini.Certified.Consonants | complete | Exactly the compulsory cch span and, at an unmarked long pada end, the alternative with bare ch survive across the two passes.
theorem complete (s : Site) (y : Form) :
    y ∈ joined.outputs s ↔
      Domain s ∧ (y = span s true ∨ (Optional s ∧ y = span s false)) := by
  rw [Pass.outputs,List.mem_map]
  constructor
  · rintro ⟨⟨⟨r,m,t⟩,o⟩,h,rfl⟩
    obtain ⟨g,_,_,eq⟩ := (trace_iff s r m t o).mp h
    obtain ⟨a,k⟩ := (reasons s (takes r)).mp ⟨r,g,rfl⟩
    cases e : takes r with
    | false => exact ⟨a,.inr ⟨k.resolve_left (by simp [e]),by simpa [e] using eq⟩⟩
    | true => exact ⟨a,.inl (by simpa [e] using eq)⟩
  · rintro ⟨a,h⟩
    have aux (b : Bool) (k : b = true ∨ Optional s) (eq : y = span s b) :
        ∃ z ∈ joined.run s, Prod.snd z = y := by
      obtain ⟨r,g,rfl⟩ := (reasons s b).mpr ⟨a,k⟩
      exact ⟨((r,mid s (takes r),record (mid s (takes r))),y),
        (trace_iff ..).mpr ⟨g,rfl,(history_iff ..).mpr rfl,eq⟩,rfl⟩
    rcases h with e|⟨k,e⟩
    · exact aux true (.inl rfl) e
    · exact aux false (.inr k) e

theorem progress (s : Site) (h : Domain s) : span s true ∈ joined.outputs s :=
  (complete ..).mpr ⟨h,.inl rfl⟩

/-- Optionality is detectable on the actual spans even if the context
itself contains other occurrences of c or ch. -/
theorem alternatives (s : Site) :
    (∃ u ∈ joined.outputs s, ∃ v ∈ joined.outputs s, u ≠ v) ↔
    Touch s ∧ Optional s := by
  constructor
  · rintro ⟨u,hu,v,hv,ne⟩
    obtain ⟨a,b⟩ := (complete s u).mp hu
    refine ⟨a.1,?_⟩
    rcases b with h|⟨h,_⟩
    · rcases ((complete s v).mp hv).2 with k|⟨k,_⟩
      · exact (ne (h.trans k.symm)).elim
      · exact k
    · exact h
  · rintro ⟨h,o⟩
    have a : Domain s := ⟨h,.inr o.1⟩
    refine ⟨_,progress s a,span s false,(complete ..).mpr ⟨a,.inr ⟨o,rfl⟩⟩,?_⟩
    intro e
    have k := congrArg List.length e
    simp [span] at k

/-- Termination is structural. Two fixed passes, at most two histories,
one realization for each offered intermediate, no retries. -/
theorem bounded (s : Site) : (joined.run s).length ≤ 2 := by
  have h : (choices s).length ≤ 2 := by
    simp only [choices]
    repeat' first | decide | split
  have count (xs : List Reason) : (xs.map fun _ => 1).sum = xs.length := by
    induction xs <;> simp [*,Nat.add_comm]
  change (((choices s).map fun r => (r,mid s (takes r))).flatMap _).length ≤ 2
  simpa [resolve,List.flatMap_map,Function.comp_def,count] using h

/-! ## Controls with the same onset, timing or vowel -/

def icchati : Site :=
  ⟨.plain ⟨[],.p .i⟩,.ch,[.p .a,.p .t,.p .i],false,2,0,6,9⟩

def hri : Site :=
  {icchati with host := .plain ⟨[.p .h,.p .r],.ii⟩,duration := 12,next := 15}

def kuti : Site :=
  {hri with
    host := .plain ⟨[.p .k,.p .u,.p .«ṭ»],.ii⟩,seam := true,rest := [.aa,.p .y,.aa]}

def words (s : Site) := (joined.outputs s).map write

theorem compulsory :
    words icchati = ["icchati"] ∧ words hri = ["hrīcchati"] ∧
    words {icchati with next := 10} = [] ∧ words {icchati with onset := .c} = [] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem optional_seam :
    write (raw (mid kuti true)) = "kuṭītchāyā" ∧
    words kuti = ["kuṭīcchāyā","kuṭīchāyā"] ∧
    words {kuti with seam := false} = ["kuṭīcchāyā"] ∧
    words {kuti with
      host := .plain ⟨[.p .k,.p .u,.p .«ṭ»],.p .i⟩,duration := 6,next := 9} = ["kuṭicchāyā"] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem particles :
    words {kuti with host := .ang .slight} = ["ācchāyā"] ∧
    words {kuti with host := .plain ⟨[],.aa⟩} = ["ācchāyā","āchāyā"] ∧
    words {kuti with host := .mang,rest := [.p .i,.p .d,.p .a,.p .t]} = ["mācchidat"] :=
  ⟨rfl,rfl,rfl⟩

end Panini.Whole.TukJoin
