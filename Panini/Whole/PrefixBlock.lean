import Panini.Whole.StackForced
import Panini.Whole.RootRetro
import Panini.Certified.ClusterChanges
import Panini.Certified.Consonants

/-!
# From a particle around √skand to both nasals of the niṣṭhā stem

The input is a bracketed occurrence of √skand and two lists of analysed
tokens in Stack order (nearest first). In ordinary speech we require
exactly one verbal prādi, immediately on the left. Remote tokens are
context only. A linked pari of exclusion, for example, has the competing
karmapravacanīya designation. Stack decides the entire layout, including
such conflicts. Its result supplies RootRetro with the actual prefix,
reference and dependencies. We specialize the past pass to that proven
attachment so its weaker local attachment test need not run again.

RootRetro ends at 8.3. From the emitted SLP1 string, test the span from
the root onset through k and a to the first n. Only ṣ licenses ṇ. The
r of pari cannot reach the n even if we ignore a prefix boundary, since
neither intervening s nor ṣ is transparent. The second n then faces
the *changed* first consonant. Thus pariṣkaṇṇa and pariskanna differ
in three places. This is an internal, unaccented stem calculation up to
8.4.41. As in RootRetro assume direct niṣṭhā without iṭ and keep both
prospective suffixes before any role selection. No ac, infinitive,
stacked preverbs, Vedic order, later recitation, inflection or sandhi.

Kāśikā (Puṣpā), 1.4.58–60, 80, 88, 90, 93 for the particle readings,
8.3.73–74 for viskanna and both pari readings including pariṣkaṇṇa,
8.4.2 and 41–43 for the interveners and internal retroflex contact.
The extension to ktavatu follows the niṣṭhā analysis in RootRetro.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
-/

namespace Panini.Whole.PrefixBlock

open Certified
open RootRetro (Pre)

structure Input where
  event : Nat
  time : Tense.Calendar
  left : List Stack.Token
  right : List Stack.Token := []

def action (x : Input) : Particles.Action := ⟨x.event,.other "skand",true⟩

def Other (x : Input) (us : List Stack.Token) :=
  ∀ u ∈ us, ¬ Stack.Prefix (action x) true u

def Designated (x : Input) (p : Pre) :=
  ∃ t us, x.left = t :: us ∧ t.word = p.key ∧
    Stack.Prefix (action x) true t ∧ Other x us ∧ Other x x.right

def silent (us : List Stack.Token) := us.map (fun _ => false)

def parse (s : String) : Option Pre :=
  if s = "vi" then some .vi else if s = "pari" then some .pari else none

theorem parse_iff (s : String) (p : Pre) : parse s = some p ↔ s = p.key := by
  cases p <;> by_cases h : s = "vi" <;> by_cases j : s = "pari" <;>
    simp_all [parse,Pre.key]

def choose (x : Input) : Option Pre :=
  match x.left with
  | [] => none
  | t :: us =>
    if (Stack.solve .ordinary (action x) true (t :: us)).contains (true :: silent us) &&
       (Stack.solve .ordinary (action x) false x.right).contains (silent x.right)
    then parse t.word else none

theorem quiet_iff (x : Input) (us : List Stack.Token) :
    silent us = us.map (Stack.bit (action x) true) ↔ Other x us := by
  have nk : (action x).root ≠ .krn := by simp [action]
  induction us with
  | nil => simp [silent,Other]
  | cons u us ih =>
    have e : false = Stack.bit (action x) true u ↔ ¬ Stack.Prefix (action x) true u := by
      rw [← Stack.bit_iff _ _ _ nk]
      cases Stack.bit (action x) true u <;> simp
    change false :: silent us = _ ↔ _
    simp only [List.map_cons,List.cons.injEq,ih,e]
    simp [Other]

theorem quiet_order (us : List Stack.Token) (b : Bool) :
    Stack.Spans .ordinary b (silent us) := by
  rw [← Stack.ordered_iff]
  induction us generalizing b with
  | nil => trivial
  | cons u us ih => exact ⟨fun h => by contradiction,ih false⟩

-- connects: Panini.Whole.StackSearch | Panini.Whole.StackForced | choose_iff | Recover the unique adjacent prefix from both solved sides, with every other token nonverbal for this event.
theorem choose_iff (x : Input) (p : Pre) :
    choose x = some p ↔ Designated x p := by
  have nk : (action x).root ≠ .krn := by simp [action]
  cases h : x.left with
  | nil => simp [choose,Designated,h]
  | cons t us =>
    have a := quiet_order us true
    have b := quiet_order x.right false
    have e (u v : Bool) : (if u && v then parse t.word else none) = some p ↔
        u = true ∧ v = true ∧ t.word = p.key := by
      cases u <;> cases v <;> simp [parse_iff]
    have eq : true = Stack.bit (action x) true t ↔ Stack.Prefix (action x) true t :=
      eq_comm.trans (Stack.bit_iff _ _ _ nk)
    simp only [choose,h,e,List.contains_iff_mem,
      Stack.exact,Stack.Valid,Stack.fits _ _ _ _ nk,Stack.first,a,b,and_true,
      List.map_cons,List.cons.injEq,quiet_iff,eq]
    simp [Designated,h,and_assoc,and_comm,and_left_comm]

def nearest (x : Input) := x.left.head?.getD {word := ""}

def request (x : Input) (p : Pre) : RootRetro.Request :=
  {pre := p,purpose := .past x.time,event := x.event,
   related := (nearest x).related,reference := (nearest x).reference}

theorem attachment {x : Input} {p : Pre} (d : Designated x p) :
    RootRetro.Attached (request x p) := by
  obtain ⟨t,us,h,_,⟨⟨m,e⟩,_⟩,_⟩ := d
  simp only [RootRetro.Attached,request,nearest,h,List.head?_cons,Option.getD_some]
  exact ⟨m.2,e,trivial⟩

/-- Reuse RootRetro's candidate, license, build and finishing functions.
The only skipped test is the attachment already proved at this gate. -/
def stems (q : RootRetro.Request) :=
  ((RootRetro.candidates q.purpose).filter (RootRetro.license q)).map
    fun k => RootRetro.carry q k (RootRetro.build k)

def shapes (x : Input) (p : Pre) :=
  (stems (request x p)).flatMap RootRetro.finish.outputs

-- connects: Panini.Whole.StackSearch | Panini.Whole.RootRetro | transfer | The actual two-sided layout discharges RootRetro's attachment test, preserving the entire list, order and multiplicities.
theorem transfer {x : Input} {p : Pre} (h : choose x = some p) :
    shapes x p = RootRetro.words (request x p) := by
  have a := (RootRetro.attached_iff _).mpr (attachment ((choose_iff ..).mp h))
  rw [RootRetro.words,RootRetro.derive,Pass.outputs_chain]
  simp [shapes,stems,Pass.outputs,RootRetro.issue,RootRetro.choices,a,Function.comp_def]

/-- The two endings are distinguished by the continuation after the
vowel of the niṣṭhā contact. z and R are ṣ and ṇ in SLP1. -/
def raw (p : Pre) (sharp long : Bool) :=
  p.key ++ (if sharp then "zkanna" else "skanna") ++ (if long then "vat" else "")

def surface (p : Pre) (sharp long : Bool) :=
  p.key ++ (if sharp then "zkaRRa" else "skanna") ++ (if long then "vat" else "")

def Admissible (p : Pre) (sharp : Bool) := sharp = false ∨ p = .pari

def Base (p : Pre) (w : String) :=
  ∃ sharp long, Admissible p sharp ∧ w = raw p sharp long

def Ready (x : Input) (p : Pre) := Designated x p ∧ Tense.Past x.time

def Domain (x : Input) := ∃ p, Ready x p

theorem shapes_iff (x : Input) (p : Pre) (w : String) (h : choose x = some p) :
    w ∈ shapes x p ↔ Tense.Past x.time ∧ Base p w := by
  rw [transfer h,RootRetro.output_iff,and_iff_right (attachment ((choose_iff ..).mp h))]
  constructor
  · rintro ⟨k,⟨time,kf⟩,pat⟩
    refine ⟨time,?_⟩
    rcases kf with rfl|rfl
    · rcases pat with eq|⟨s,eq⟩
      · exact ⟨false,false,.inl rfl,by cases p <;> exact eq⟩
      · exact ⟨true,false,.inr (s.1.resolve_right (by decide)),by cases p <;> exact eq⟩
    · rcases pat with eq|⟨s,eq⟩
      · exact ⟨false,true,.inl rfl,by cases p <;> exact eq⟩
      · exact ⟨true,true,.inr (s.1.resolve_right (by decide)),by cases p <;> exact eq⟩
  · rintro ⟨time,z,v,g,rfl⟩
    cases z
    · cases v
      · exact ⟨.kta,⟨time,.inl rfl⟩,.inl (by cases p <;> rfl)⟩
      · exact ⟨.ktavatu,⟨time,.inr rfl⟩,.inl (by cases p <;> rfl)⟩
    · obtain rfl := g.resolve_left (by decide)
      cases v
      · exact ⟨.kta,⟨time,.inl rfl⟩,.inr ⟨⟨.inl rfl,by simp⟩,rfl⟩⟩
      · exact ⟨.ktavatu,⟨time,.inr rfl⟩,.inr ⟨⟨.inl rfl,by simp⟩,rfl⟩⟩

structure Site where
  pre : Pre
  word : String

def enter (x : Input) : List (Pre × Site) :=
  match choose x with
  | none => []
  | some p => (shapes x p).map fun w => (p,⟨p,w⟩)

def Before (x : Input) (p : Pre) (q : Site) :=
  Ready x p ∧ q.pre = p ∧ Base p q.word

theorem enter_iff (x : Input) (p : Pre) (q : Site) :
    (p,q) ∈ enter x ↔ Before x p q := by
  rcases q with ⟨r,w⟩
  cases h : choose x with
  | none => simp [enter,h,Before,Ready,← choose_iff]
  | some a =>
    simp only [enter,h,List.mem_map,Prod.mk.injEq,Site.mk.injEq,Before,Ready,
      ← choose_iff,Option.some.injEq,shapes_iff x a _ h]
    constructor
    · rintro ⟨_,⟨t,b⟩,rfl,rfl,rfl⟩
      exact ⟨⟨rfl,t⟩,rfl,b⟩
    · rintro ⟨⟨rfl,t⟩,rfl,b⟩
      exact ⟨_,⟨t,b⟩,rfl,rfl,rfl⟩

def prepare : Pass Input Pre Site where
  accepts := Domain
  allows := Before
  run := enter
  checked := enter_iff
  progress := by
    intro x
    constructor
    · rintro ⟨p,d⟩
      exact ⟨p,⟨p,raw p false false⟩,d,rfl,false,false,.inl rfl,rfl⟩
    · rintro ⟨p,_,h,_⟩
      exact ⟨p,h⟩

/-! Inspect the actual emitted string. The offsets below point to the
first and second dental nasal in every licensed intermediate. -/

def pos (q : Site) := q.pre.key.length + 3

def letter (c : Char) : ClusterChanges.Letter :=
  ((Grammar.Phonemes.readSound? c).map ClusterChanges.lit).getD .other

def span (q : Site) (i : Nat) : ClusterChanges.Local :=
  let w := q.word.toList
  let src := letter (w[i]?.getD '?')
  let gap := ((w.drop (i+1)).take (pos q - (i+1))).map letter
  let target := letter (w[pos q]?.getD '?')
  ⟨{ClusterChanges.propose src gap with target},0,0⟩

/-- The r proposal fails even on the more permissive assumption that
the entire string forms one pada for this test. -/
theorem r_blocked (z v : Bool) :
    ¬ ClusterChanges.SeparatedSpec (span ⟨.pari,raw .pari z v⟩ 2) := by
  rw [← ClusterChanges.exactSeparated.iff_spec]
  cases z <;> cases v <;> decide

def atRoot (q : Site) := span q q.pre.key.length

def alter (w : List Char) (i : Nat) (change : Bool) :=
  if change then w.set i 'R' else w

def afterFirst (q : Site) (a : Bool) := alter q.word.toList (pos q) a

def contact (q : Site) (a : Bool) : Consonants.Contact :=
  let w := afterFirst q a
  let readAt := fun i : Nat => (w[i]?.bind Grammar.Phonemes.readSound?).getD .h
  ⟨readAt (pos q + 1),readAt (pos q),true,.internal,false,.«ṇ»⟩

abbrev Edits := Bool × Bool

def edits (q : Site) : Edits :=
  let a := ClusterChanges.separated (atRoot q)
  (a,Consonants.runRetro (contact q a))

def Changes (q : Site) (e : Edits) :=
  (e.1 = true ↔ ClusterChanges.SeparatedSpec (atRoot q)) ∧
  (e.2 = true ↔ Consonants.retroSpec (contact q e.1))

def write (q : Site) (e : Edits) :=
  String.mk (alter (afterFirst q e.1) (pos q+1) e.2)

-- connects: Panini.Certified.ClusterChanges | Panini.Certified.Consonants | edits_iff | The first nasal's actual replacement is the left neighbor for the internal contact test on the second nasal.
theorem edits_iff (q : Site) (e : Edits) : edits q = e ↔ Changes q e := by
  rcases e with ⟨a,b⟩
  simp only [Changes,← ClusterChanges.exactSeparated.iff_spec,
    ← Consonants.exactRetroflex.iff_spec,← Bool.eq_iff_iff,edits,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

def finish : Pass Site Edits String where
  accepts _ := True
  allows q e w := Changes q e ∧ w = write q e
  run q := [(edits q,write q (edits q))]
  checked := by
    intro q e w
    rw [List.mem_singleton,Prod.mk.injEq,← edits_iff]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
  progress q := iff_of_true trivial ⟨edits q,_,(edits_iff q _).mp rfl,rfl⟩

theorem feeds : prepare.Feeds finish := fun _ _ _ _ => trivial

def pipeline := prepare.chain finish feeds

def words (x : Input) := pipeline.outputs x

theorem effect (p : Pre) (z v : Bool) :
    edits ⟨p,raw p z v⟩ = (z,z) ∧
    write ⟨p,raw p z v⟩ (z,z) = surface p z v := by
  cases p <;> cases z <;> cases v <;> decide

theorem trace_iff (x : Input) (p : Pre) (q : Site) (e : Edits) (w : String) :
    ((p,q,e),w) ∈ pipeline.run x ↔
      Before x p q ∧ Changes q e ∧ w = write q e :=
  pipeline.checked x (p,q,e) w

/-- Every history retains both n or changes both. In particular the
mixed spellings are unavailable even if one kept only the 8.4.2 edit. -/
theorem paired {x : Input} {p : Pre} {q : Site} {e : Edits} {w : String}
    (h : ((p,q,e),w) ∈ pipeline.run x) :
    ∃ z v, Admissible p z ∧ q.word = raw p z v ∧ e = (z,z) ∧ w = surface p z v := by
  obtain ⟨⟨_,eq,z,v,g,m⟩,a,b⟩ := (trace_iff ..).mp h
  have t : q = ⟨p,raw p z v⟩ := by cases q; simp_all
  subst q
  have k := (edits_iff _ _).mpr a
  rw [(effect p z v).1] at k
  subst e
  exact ⟨z,v,g,rfl,rfl,b.trans (effect p z v).2⟩

/-- Independent of both algorithms. Only token evidence, past time
and the joint pattern of the initial sibilant and the two nasals occur. -/
def Licensed (x : Input) (w : String) :=
  ∃ p z v, Ready x p ∧ Admissible p z ∧ w = surface p z v

-- connects: Panini.Whole.StackForced | Panini.Whole.RootRetro | sound_complete | An ordinary single preverb of the past event controls all three internal consonants of each niṣṭhā stem.
theorem sound_complete (x : Input) (w : String) : w ∈ words x ↔ Licensed x w := by
  rw [words,Pass.realizes]
  constructor
  · rintro ⟨⟨p,q,e⟩,a⟩
    have h := (pipeline.checked x (p,q,e) w).mpr a
    obtain ⟨z,v,g,_,_,m⟩ := paired h
    exact ⟨p,z,v,((trace_iff ..).mp h).1.1,g,m⟩
  · rintro ⟨p,z,v,d,g,rfl⟩
    let q : Site := ⟨p,raw p z v⟩
    refine ⟨(p,q,z,z),(pipeline.checked ..).mp ((trace_iff ..).mpr ?_)⟩
    exact ⟨⟨d,rfl,z,v,g,rfl⟩,(edits_iff q _).mp (effect p z v).1,(effect p z v).2.symm⟩

theorem progress (x : Input) : words x ≠ [] ↔ Domain x := by
  simpa [words,Pass.outputs] using (pipeline.productive x).symm

theorem witness (x : Input) (p : Pre) (d : Ready x p) (v : Bool) :
    surface p false v ∈ words x :=
  (sound_complete ..).mpr ⟨p,false,v,d,.inl rfl,rfl⟩

theorem continues {x : Input} {p : Pre} {q : Site} (h : (p,q) ∈ enter x) :
    ∃ e w, ((p,q,e),w) ∈ pipeline.run x :=
  prepare.continues finish feeds h

/-- Both scans descend their respective token lists. On each side
the non-kṛñ action has at most one reading. The single resulting
request has at most four stems, each finished by two bounded edits. -/
theorem bound (x : Input) :
    (Stack.solve .ordinary (action x) true x.left).length ≤ 1 ∧
    (Stack.solve .ordinary (action x) false x.right).length ≤ 1 ∧
    (words x).length ≤ 4 := by
  have nk : (action x).root ≠ .krn := by simp [action]
  refine ⟨?_,?_,?_⟩
  · rw [← Stack.count_eq]
    exact Stack.deterministic _ _ _ _ nk
  · rw [← Stack.count_eq]
    exact Stack.deterministic _ _ _ _ nk
  · have ft (qs : List Site) : (qs.flatMap finish.outputs).length = qs.length := by
      induction qs with
      | nil => rfl
      | cons q qs ih =>
        rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
        change 1 + qs.length = qs.length + 1
        exact Nat.add_comm _ _
    rw [words,pipeline,Pass.outputs_chain,ft,Pass.outputs,List.length_map]
    change (enter x).length ≤ 4
    cases h : choose x with
    | none => simp [enter,h]
    | some p =>
      simp only [enter,h,List.length_map,transfer h]
      exact RootRetro.bounded _

private def pari : Stack.Token := {word := "pari",related := [5,8]}
private def far : Stack.Token := {word := "vi",related := [8]}
private def sample : Input :=
  {event := 5,time := ⟨10,6,0,⟨3,some 2⟩,[]⟩,left := [pari,far],right := [far]}

theorem contrast :
    words sample = ["pariskanna","parizkaRRa","pariskannavat","parizkaRRavat"] ∧
    words {sample with left := [{pari with word := "vi"},far]} =
      ["viskanna","viskannavat"] ∧
    "parizkaRna" ∉ words sample ∧ "pariskaRRa" ∉ words sample := by decide

theorem controls :
    words {sample with left := [{pari with sense := .exclusion},far]} = [] ∧
    words {sample with left := [far,pari]} = [] ∧
    words {sample with left := [],right := [pari]} = [] ∧
    words {sample with left := [{pari with related := [8]}]} = [] ∧
    words {sample with right := [pari]} = [] ∧
    words {sample with time := {sample.time with more := [⟨1,none⟩]}} = [] := by decide

end Panini.Whole.PrefixBlock
