import Panini.Whole.Pass
import Panini.Certified.Tense
import Panini.Certified.Mood
import Panini.Certified.StemChanges
import Panini.Certified.Sandhi
import Panini.Grammar.Phonemes

/-!
# Time, the reach of māṅ and the left edge of the resulting verbal host

One ordinary bhāṣā predicate, either directly apprehended past narration
or a prohibition. In narration we exclude recollection, independent sma,
other overriding particles, vārttikas and special lexical licences. The
calendar contains all readings of the event. It is ignored in the scope
of māṅ. Each particle has its lexical reading and māṅ has a target event.
The word list preserves the original order immediately before the verb,
including words with other targets. Only sma following a prohibitive is
relevant here. A homophone without ṅ supplies no prohibitive link.

The caller supplies two nonempty unaugmented allomorphs for the same
predicate at this boundary, one for each possible lakāra. These include
any prior onset changes. The opaque tail may include further unchanged
material. No inference of lexical identity, internal stem formation, person
or endings. We return the connected sounds and retain the added udātta
location in the pre-coalescence history. Final accent, external preverbs,
conditional lṛṅ, Vedic 6.4.73/75, pluta and other 6.4 changes are outside.

Kāśikā, Puṣpā edition, including the mixed-date exclusion, the position
of sma and the intervening bhavān examples, and āṭ with all vowels.
* 3.2.110–111 https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
* 3.3.175–176 https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
* 6.4.71–72,74 https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
* 6.1.90 https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
-/

namespace Panini.Whole.PastContext
open Certified Batch Grammar Integration
open B126 (Phone)
open Sandhi (Letter)

inductive Token where
  | mang (event : Nat) | ma | sma | other
  deriving DecidableEq

inductive Kind where
  | aorist | imperfect
  deriving DecidableEq

structure Host where
  first : Phone
  tail : List Phone
  deriving DecidableEq

structure Input where
  event : Nat
  words : List Token
  time : Tense.Calendar
  stem : Kind → Host

/-- Two distinct conditions on the unfiltered word sequence. -/
def Linked (x : Input) := ∃ l r, x.words = l ++ Token.mang x.event :: r
def Immediate (x : Input) := ∃ l r, x.words = l ++ Token.mang x.event :: .sma :: r

theorem immediate_link {x : Input} (h : Immediate x) : Linked x := by
  obtain ⟨l,r,e⟩ := h
  exact ⟨l,.sma :: r,e⟩

def following : List Token → Mood.Following
  | .sma :: _ => .sma
  | _ => .other

/-- The verb itself counts as a non-sma next word at the end. -/
def scan (event : Nat) : List Token → List Mood.Following
  | [] => []
  | w :: ws => if w = .mang event then following ws :: scan event ws else scan event ws

theorem scan_iff (event : Nat) (ws : List Token) (f : Mood.Following) :
    f ∈ scan event ws ↔
    ∃ l r, ws = l ++ Token.mang event :: r ∧ following r = f := by
  induction ws with
  | nil =>
    constructor
    · simp [scan]
    · rintro ⟨l,r,h,_⟩
      cases l <;> cases h
  | cons w ws ih =>
    have first : f ∈ scan event (w :: ws) ↔
        (w = .mang event ∧ following ws = f) ∨ f ∈ scan event ws := by
      by_cases h : w = .mang event <;> simp [scan,h,eq_comm]
    rw [first,ih]
    constructor
    · rintro (⟨rfl,h⟩ | ⟨l,r,h,k⟩)
      · exact ⟨[],ws,rfl,h⟩
      · exact ⟨w :: l,r,congrArg (w :: ·) h,k⟩
    · rintro ⟨l,r,h,k⟩
      cases l with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at h
        exact .inl ⟨h.1,(congrArg following h.2).trans k⟩
      | cons a l =>
        simp only [List.cons_append,List.cons.injEq] at h
        exact .inr ⟨l,r,h.2,k⟩

def query (x : Input) (t : Mood.Tense) : Mood.Query :=
  {proposed := .tense t, event := x.event,
   units := (scan x.event x.words).map fun f => [.mang f]}

def prohibit (x : Input) :=
  Mood.run .direct Mood.prohibitive (Mood.single (.tense .lung)) (query x .lung)
def paired (x : Input) :=
  Mood.run .direct Mood.prohibitiveSma (Mood.two (.tense .lang) (.tense .lung))
    (query x .lang)

private theorem occurs (x : Input) (t : Mood.Tense) (f : Mood.Following) :
    Mood.Occurs (query x t) (.mang f) ↔ f ∈ scan x.event x.words := by
  simp only [Mood.Occurs,query,List.mem_map]
  constructor
  · rintro ⟨_,⟨a,h,rfl⟩,k⟩
    simp at k
    exact k ▸ h
  · exact fun h => ⟨[.mang f],⟨f,h,rfl⟩,by simp⟩

theorem prohibit_iff (x : Input) : prohibit x = true ↔ Linked x := by
  rw [prohibit,Mood.exactProhibitive.iff_spec]
  change Mood.Verb _ ∧ (∃ f, Mood.Occurs (query x .lung) (.mang f)) ∧ _ ↔ _
  have v : Mood.Verb (query x .lung) := .inl rfl
  simp only [v,occurs,scan_iff,true_and]
  constructor
  · rintro ⟨⟨_,l,r,h,_⟩,_⟩
    exact ⟨l,r,h⟩
  · rintro ⟨l,r,h⟩
    exact ⟨⟨following r,l,r,h,rfl⟩,rfl⟩

theorem paired_iff (x : Input) : paired x = true ↔ Immediate x := by
  rw [paired,Mood.exactProhibitiveSma.iff_spec,Mood.ProhibitiveSma,occurs,scan_iff]
  constructor
  · rintro ⟨_,⟨l,r,h,k⟩,_⟩
    cases r with
    | nil => contradiction
    | cons w r =>
      cases w <;> first | contradiction | exact ⟨l,r,h⟩
  · rintro ⟨l,r,h⟩
    exact ⟨.inl rfl,⟨l,.sma :: r,h,rfl⟩,.inl rfl⟩

def dated (x : Input) (s : Tense.Sign) : Tense.Base :=
  {time := x.time, result := .give s, root := .other x.event}

def select (x : Input) : List Kind :=
  if prohibit x then (if paired x then [.aorist,.imperfect] else [.aorist])
  else if Tense.imperfect (dated x .lan) then [.imperfect]
  else if Tense.aorist (dated x .lun) then [.aorist]
  else []

def Supported (x : Input) := Linked x ∨ Tense.Past x.time

def Licensed (x : Input) : Kind → Prop
  | .aorist => Linked x ∨ (Tense.Past x.time ∧ ¬ Tense.Earlier x.time)
  | .imperfect => Immediate x ∨ (¬ Linked x ∧ Tense.Earlier x.time)

-- connects: Panini.Certified.Tense | Panini.Certified.Mood | select_iff | The syntactic target overrides date selection. Only immediate sma admits a second history.
theorem select_iff (x : Input) (t : Kind) : t ∈ select x ↔ Licensed x t := by
  have older : Tense.imperfect (dated x .lan) = true ↔ Tense.Earlier x.time := by
    rw [Tense.exactEarlier.iff_spec]
    simp [Tense.ImperfectLaw,dated]
  have past : Tense.aorist (dated x .lun) = true ↔ Tense.Past x.time := by
    rw [Tense.exactPast.iff_spec]
    simp [Tense.AoristLaw,dated]
  by_cases l : Linked x
  · by_cases i : Immediate x <;> cases t <;>
      simp [select,Licensed,prohibit_iff,paired_iff,l,i]
  · have n : ¬ Immediate x := fun h => l (immediate_link h)
    by_cases o : Tense.Earlier x.time <;> by_cases p : Tense.Past x.time <;>
      cases t <;> simp [select,Licensed,prohibit_iff,l,n,older,past,o,p]

theorem license_exists (x : Input) : Supported x ↔ ∃ t, Licensed x t := by
  constructor
  · rintro (l | p)
    · exact ⟨.aorist,.inl l⟩
    · by_cases l : Linked x
      · exact ⟨.aorist,.inl l⟩
      by_cases o : Tense.Earlier x.time
      · exact ⟨.imperfect,.inr ⟨l,o⟩⟩
      · exact ⟨.aorist,.inr ⟨p,o⟩⟩
  · rintro ⟨t,h⟩
    cases t with
    | aorist => exact h.imp_right And.left
    | imperfect => exact h.imp immediate_link fun k => k.2.1

structure Site where
  tense : Kind
  host : Host
  blocked : Bool
  deriving DecidableEq

def prepare (x : Input) (t : Kind) : Site := ⟨t,x.stem t,prohibit x⟩

def Prepared (x : Input) (t : Kind) (s : Site) :=
  Licensed x t ∧ s.tense = t ∧ s.host = x.stem t ∧ (s.blocked = true ↔ Linked x)

theorem prepared_iff (x : Input) (t : Kind) (s : Site) :
    Prepared x t s ↔ Licensed x t ∧ s = prepare x t := by
  cases s with
  | mk u h b =>
    rw [Prepared,← prohibit_iff]
    cases b <;> cases e : prohibit x <;> simp [prepare,e]

def histories : Pass Input Kind Site where
  accepts := Supported
  allows := Prepared
  run x := (select x).map fun t => (t,prepare x t)
  checked := by
    intro x t s
    simp only [List.mem_map,select_iff,prepared_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨_,k,rfl,rfl⟩
      exact ⟨k,rfl⟩
    · rintro ⟨k,rfl⟩
      exact ⟨t,k,rfl,rfl⟩
  progress := by
    intro x
    simp [prepared_iff,license_exists]

/-! The marker selects an actual pre-contact host and records the added
accent in that host. Only the winning āṭ exposes the graded junction. -/

inductive Mark where
  | bare | short | long
  deriving DecidableEq

def code (p : Phone) := Strong.slp (Phonemes.from126 p)

def raw (h : Host) : Mark → List Phone × Option Nat
  | .bare => (h.first :: h.tail,none)
  | .short => (.p .a :: h.first :: h.tail,some 0)
  | .long => (.aa :: h.first :: h.tail,some 0)

def trial (s : Site) (m : Mark) : StemChanges.Past :=
  ⟨match s.tense with | .aorist => .lung | .imperfect => .lang,
   if s.blocked then .prohibitiveMang else .other,code s.host.first,s.host.tail.map code,
   ((raw s.host m).1.map code,(raw s.host m).2)⟩

def edit (s : Site) : Option Mark :=
  if StemChanges.forbidPast (trial s .bare) then some .bare
  else if StemChanges.longPast (trial s .long) then some .long
  else if StemChanges.addPast 'a' (trial s .short) then some .short
  else none

def Wins (s : Site) : Mark → Prop
  | .bare => s.blocked = true
  | .short => s.blocked = false ∧ s.host.first.vowel = false
  | .long => s.blocked = false ∧ s.host.first.vowel = true

private theorem onset (p : Phone) :
    code p ∈ StemChanges.vowels ↔ p.vowel = true := by
  cases p with
  | p sym => cases sym <;> decide
  | _ => decide

private theorem domain (s : Site) (m : Mark) : StemChanges.PastDomain (trial s m) := by
  cases h : s.tense <;> simp [StemChanges.PastDomain,trial,h]

theorem edit_eq (s : Site) : edit s =
    some (if s.blocked then .bare else if s.host.first.vowel then .long else .short) := by
  have b : StemChanges.forbidPast (trial s .bare) = true ↔ s.blocked = true := by
    rw [StemChanges.exactForbidPast.iff_spec,StemChanges.ForbidPast,and_iff_right (domain _ _)]
    cases h : s.blocked <;> simp [trial,raw,h]
  have a : StemChanges.longPast (trial s .long) = true ↔ s.host.first.vowel = true := by
    rw [StemChanges.exactLongPast.iff_spec,StemChanges.LongPast,and_iff_right (domain _ _)]
    exact ⟨fun h => (onset _).mp h.1,fun h => ⟨(onset _).mpr h,rfl,rfl⟩⟩
  have d : StemChanges.addPast 'a' (trial s .short) = true :=
    (StemChanges.exactPast.iff_spec _).mpr ⟨domain _ _,rfl,rfl⟩
  simp only [edit,b,a,d,if_true]
  cases s.blocked <;> cases s.host.first.vowel <;> rfl

theorem edit_iff (s : Site) (m : Mark) : edit s = some m ↔ Wins s m := by
  rw [edit_eq]
  cases m <;> cases b : s.blocked <;> cases v : s.host.first.vowel <;> simp [Wins,b,v]

abbrev Form := List Letter

def contact (p : Phone) (z : Form) : Sandhi.Augment :=
  ⟨⟨.ordinary .aa,.ordinary p,true,z⟩,.augmentAt⟩

/-- The five possible spans include both liquid followers. -/
def spans : List Form :=
  [[Sandhi.aa],[Sandhi.basic .ai],[Sandhi.basic .au],
   [Sandhi.aa,Sandhi.basic .r],[Sandhi.aa,Sandhi.basic .l]]

def fuse (p : Phone) := spans.filter fun z => Sandhi.augment (contact p z)

theorem fuse_iff (p : Phone) (z : Form) :
    z ∈ fuse p ↔ (p.radical,z) ∈ Sandhi.vrddhiRows := by
  have inc : (p.radical,z) ∈ Sandhi.vrddhiRows → z ∈ spans := by
    intro h
    have k := List.mem_map_of_mem (f := Prod.snd) h
    simp only [Sandhi.vrddhiRows,List.map_cons,List.map_nil,List.mem_cons,
      List.not_mem_nil] at k
    simp only [spans,List.mem_cons,List.not_mem_nil]
    rcases k with k | k | k | k | k | k | k | k | k | k <;> simp [k]
  rw [fuse,List.mem_filter,Sandhi.exactAt.iff_spec]
  simp only [Sandhi.AugmentGrade,contact,Sandhi.Graded,Sandhi.Letter.base,
    Option.some.injEq,exists_eq_left',true_and]
  exact ⟨fun h => h.2.2,fun h => ⟨inc h,rfl,h⟩⟩

private theorem fuse_length (p : Phone) : (fuse p).length = if p.vowel then 1 else 0 := by
  cases p with
  | p sym => cases sym <;> decide
  | _ => decide

def letters (ps : List Phone) : Form := ps.map Letter.ordinary

def realize (h : Host) (m : Mark) : List Form :=
  match m with
  | .long => (fuse h.first).map fun z => z ++ letters h.tail
  | _ => [letters (raw h m).1]

def Spelled (h : Host) (m : Mark) (out : Form) : Prop :=
  match m with
  | .bare => out = .ordinary h.first :: letters h.tail
  | .short => out = Sandhi.basic .a :: .ordinary h.first :: letters h.tail
  | .long => ∃ z, (h.first.radical,z) ∈ Sandhi.vrddhiRows ∧ out = z ++ letters h.tail

theorem realize_iff (h : Host) (m : Mark) (out : Form) :
    out ∈ realize h m ↔ Spelled h m out := by
  cases m <;> simp [realize,Spelled,letters,raw,Sandhi.basic,List.mem_map,
    fuse_iff,eq_comm (a := out)]

def changes (s : Site) : List (Mark × Form) :=
  (edit s).toList.flatMap fun m => (realize s.host m).map (m,·)

-- connects: Panini.Certified.StemChanges | Panini.Certified.Sandhi | changes_iff | Resolve prohibition and vowel precedence before exposing the āṭ junction with the actual onset.
theorem changes_iff (s : Site) (m : Mark) (out : Form) :
    (m,out) ∈ changes s ↔ Wins s m ∧ Spelled s.host m out := by
  simp [changes,List.mem_flatMap,List.mem_map,realize_iff,edit_iff]

theorem one_change (s : Site) : (changes s).length = 1 := by
  rw [changes,edit_eq]
  cases b : s.blocked <;> cases v : s.host.first.vowel <;>
    simp [realize,fuse_length,v]

def morphology : Pass Site Mark Form where
  accepts _ := True
  allows s m out := Wins s m ∧ Spelled s.host m out
  run := changes
  checked := changes_iff
  progress := by
    intro s
    have h := one_change s
    cases e : changes s with
    | nil => simp [e] at h
    | cons u us =>
      exact iff_of_true trivial ⟨u.1,u.2,(changes_iff ..).mp (by rw [e]; simp)⟩

theorem safe : histories.Feeds morphology := by
  intro _ _ _ _
  exact trivial

def grammar := histories.chain morphology safe

/-- The fully observed trace includes the selected stem, the mark and
the pre-coalescence accent available as (raw s.host m).2. -/
theorem trace_iff (x : Input) (t : Kind) (s : Site) (m : Mark) (out : Form) :
    ((t,s,m),out) ∈ grammar.run x ↔
      Prepared x t s ∧ Wins s m ∧ Spelled s.host m out :=
  grammar.checked x (t,s,m) out

/-- Surface criterion solely in terms of dates, word positions, current
segment classes and the vṛddhi correspondence. -/
def Surface (x : Input) (t : Kind) (out : Form) : Prop :=
  let h := x.stem t
  (Linked x ∧ out = .ordinary h.first :: letters h.tail) ∨
  (¬ Linked x ∧ h.first.vowel = false ∧
    out = Sandhi.basic .a :: .ordinary h.first :: letters h.tail) ∨
  (¬ Linked x ∧ h.first.vowel = true ∧
    ∃ z, (h.first.radical,z) ∈ Sandhi.vrddhiRows ∧ out = z ++ letters h.tail)

-- connects: Panini.Certified.Mood | Panini.Certified.StemChanges | result_iff | The same linked word licenses the history and removes both potential augments, including the source of vowel coalescence.
-- connects: Panini.Certified.Tense | Panini.Certified.Sandhi | result_iff | Date alternatives choose the actual allomorph whose onset determines the surviving initial span.
theorem result_iff (x : Input) (out : Form) :
    out ∈ grammar.outputs x ↔ ∃ t, Licensed x t ∧ Surface x t out := by
  rw [grammar.realizes]
  change (∃ path : Kind × Site × Mark,
    Prepared x path.1 path.2.1 ∧ Wins path.2.1 path.2.2 ∧
    Spelled path.2.1.host path.2.2 out) ↔ _
  simp only [Prod.exists,prepared_iff]
  apply exists_congr
  intro t
  constructor
  · rintro ⟨s,m,⟨k,rfl⟩,w,r⟩
    refine ⟨k,?_⟩
    cases m with
    | bare => exact .inl ⟨(prohibit_iff x).mp w,r⟩
    | short => exact .inr (.inl ⟨mt (prohibit_iff x).mpr (Bool.eq_false_iff.mp w.1),w.2,r⟩)
    | long => exact .inr (.inr ⟨mt (prohibit_iff x).mpr (Bool.eq_false_iff.mp w.1),w.2,r⟩)
  · rintro ⟨k,h⟩
    refine ⟨prepare x t,?_⟩
    rcases h with ⟨l,r⟩ | ⟨l,v,r⟩ | ⟨l,v,r⟩
    · exact ⟨.bare,⟨k,rfl⟩,(prohibit_iff _).mpr l,r⟩
    · exact ⟨.short,⟨k,rfl⟩,⟨Bool.eq_false_iff.mpr (mt (prohibit_iff x).mp l),v⟩,r⟩
    · exact ⟨.long,⟨k,rfl⟩,⟨Bool.eq_false_iff.mpr (mt (prohibit_iff x).mp l),v⟩,r⟩

theorem progress (x : Input) : Supported x ↔ grammar.run x ≠ [] :=
  grammar.productive x

theorem every_history (x : Input) (t : Kind) (k : Licensed x t) :
    ∃ m out, ((t,prepare x t,m),out) ∈ grammar.run x :=
  histories.continues morphology safe
    ((histories.checked ..).mpr ((prepared_iff ..).mpr ⟨k,rfl⟩))

/-- Structural recursion on the preceding words, finite date scans and
two acyclic passes. No search fuel. Each selected history gives exactly
one trace, so the only possible branching is the māṅ-sma alternative. -/
theorem count (x : Input) : (grammar.run x).length = (select x).length := by
  have h (ps : List (Kind × Site)) :
      (ps.flatMap fun (t,s) => (changes s).map fun (m,out) => ((t,s,m),out)).length =
        ps.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rcases p with ⟨t,s⟩
      simp only [List.flatMap_cons,List.length_append,List.length_map,one_change,
        ih,List.length_cons,Nat.add_comm 1]
  exact (h (histories.run x)).trans (by simp [histories])

theorem bounded (x : Input) : (grammar.run x).length ≤ 2 ∧
    ((grammar.run x).length = 2 ↔ Immediate x) := by
  rw [count]
  by_cases l : Linked x
  · by_cases p : Immediate x <;> simp [select,prohibit_iff,paired_iff,l,p]
  · have n : ¬ Immediate x := fun h => l (immediate_link h)
    simp only [select,prohibit_iff,l,if_false,n]
    cases Tense.imperfect (dated x .lan) <;> cases Tense.aorist (dated x .lun) <;> decide

/-! Controls using the endings already present in the cited examples. -/
private def see : Kind → Host
  | .aorist => ⟨.ii,[.p .k,.p .«ṣ»,.p .i,.p .«ṣ»,.p .«ṭ»,.p .a]⟩
  | .imperfect => ⟨.ii,[.p .k,.p .«ṣ»,.p .a,.p .t,.p .a]⟩

private def make : Kind → Host
  | .aorist => ⟨.p .k,[.aa,.p .r,.p .«ṣ»,.ii,.p .t]⟩
  | .imperfect => ⟨.p .k,[.p .a,.p .r,.p .o,.p .t]⟩

private def yesterday : Input :=
  ⟨7,[],⟨40,30,0,⟨22,some 2⟩,[]⟩,see⟩

private def mixed := {yesterday with time := {yesterday.time with more := [⟨35,some 2⟩]}}
private def current := {yesterday with time := {yesterday.time with first := ⟨35,none⟩}}

private def spelling (o : Form) : Option String := do
  let ps ← o.mapM fun a => match a with
    | .ordinary p => some (Phonemes.from126 p)
    | _ => none
  return Nasal.spell ps

private def wordsOf (x : Input) := (grammar.outputs x).map spelling

example : wordsOf yesterday = [some "aikṣata"] ∧
    wordsOf mixed = [some "aikṣiṣṭa"] ∧ wordsOf current = [] := by decide

example : wordsOf {current with words := [.mang 7,.sma,.other]} =
    [some "īkṣiṣṭa",some "īkṣata"] ∧
    wordsOf {current with words := [.mang 7,.other,.sma]} = [some "īkṣiṣṭa"] ∧
    wordsOf {current with words := [.mang 6,.sma]} = [] ∧
    wordsOf {current with words := [.ma,.sma]} = [] := by decide

example : wordsOf {yesterday with stem := make} = [some "akarot"] ∧
    wordsOf {yesterday with stem := make,words := [.mang 7,.other]} = [some "kārṣīt"] ∧
    wordsOf {yesterday with stem := make,words := [.mang 7,.sma]} =
      [some "kārṣīt",some "karot"] := by decide

end Panini.Whole.PastContext
