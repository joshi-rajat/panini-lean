import Panini.RuleExact
import Panini.Batch.B004
import Panini.Elision
import Panini.Derivation.Homogeneity
import Panini.Context
import Panini.Batch.B175

/-!
# Local interpretation of the technical rules in 1.1

Each test concerns a single prescription or a single proposed
designation. Negative answers exclude this licence. They do not
exclude other rules licensing the same spelling. In particular,
1.1.73–75 give distinct sufficient grounds for the same designation.

For positional rules use one normalized SLP1 character per segment,
including one for each diphthong and aspirate. Accent and nasality
play no part in locating a vowel. In that representation a protracted
vowel has its own family's vowel code, without a separate timing
symbol. Each sound in an edit stands for an intact segment.
A citation, by contrast, can also contain explicit markers. Existing
terms and prescriptions are supplied in their grammatical analyses.
-/

namespace Panini.Certified.Technical

open Batch
open B004 (vowel)
abbrev Form := List Char

/-! ### The last vowel and two different right edges -/

structure Cut where
  pre : Form
  v : Char
  post : Form
  deriving DecidableEq, Repr

def lastV : Form → Option Cut
  | [] => none
  | a :: xs =>
    match lastV xs with
    | some c => some {c with pre := a :: c.pre}
    | none => if vowel a then some ⟨[],a,xs⟩ else none

def SilentCoda (xs : Form) := ∀ c ∈ xs, vowel c = false

theorem noV (xs : Form) : lastV xs = none ↔ SilentCoda xs := by
  induction xs with
  | nil => simp [lastV,SilentCoda]
  | cons a xs ih =>
    have e : SilentCoda (a :: xs) ↔ vowel a = false ∧ SilentCoda xs :=
      List.forall_mem_cons
    rw [e,← ih]
    cases h : lastV xs <;> cases ha : vowel a <;> simp [lastV,h,ha]

theorem cut_sound {xs : Form} {c : Cut} (h : lastV xs = some c) :
    xs = c.pre ++ c.v :: c.post ∧ vowel c.v = true ∧ SilentCoda c.post := by
  induction xs generalizing c with
  | nil => contradiction
  | cons a xs ih =>
    cases hs : lastV xs with
    | none =>
      cases ha : vowel a <;> simp [lastV,hs,ha] at h
      subst c
      exact ⟨rfl,ha,(noV _).mp hs⟩
    | some z =>
      simp [lastV,hs] at h
      subst c
      exact ⟨congrArg (a :: ·) (ih hs).1,(ih hs).2⟩

theorem cut_complete (l : Form) (a : Char) (r : Form)
    (ha : vowel a = true) (hr : SilentCoda r) :
    lastV (l ++ a :: r) = some ⟨l,a,r⟩ := by
  induction l with
  | nil => simp [lastV,(noV _).mpr hr,ha]
  | cons x xs ih => simp [lastV,ih]

def tiRun (q : Form × Form) :=
  (lastV q.1).any fun c => c.v :: c.post == q.2

def tiSpec (q : Form × Form) : Prop :=
  ∃ l a r, q.1 = l ++ a :: r ∧ vowel a = true ∧ SilentCoda r ∧ q.2 = a :: r

-- coverage: 1.1.64 | exactTi | The entire suffix from the last vowel is ṭi, with no result on a vowelless input.
-- reading: 1.1.64 | exactTi | Kāśikā selects the last of the vowels and includes every sound from it onward | The host and a proposed segment sequence, each in normalized sound units | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactTi : RuleExact "1.1.64" tiRun tiSpec := by
  refine ⟨?_,⟨("agnicit".data,"it".data),by decide⟩,⟨("agnicit".data,"i".data),by decide⟩⟩
  intro q
  constructor
  · intro h
    cases e : lastV q.1 with
    | none => simp [tiRun,e] at h
    | some c =>
      obtain ⟨hw,hv,hc⟩ := cut_sound e
      exact ⟨_,_,_,hw,hv,hc,by symm; simpa [tiRun,e] using h⟩
  · rintro ⟨l,a,r,he,hv,hc,hq⟩
    simp [tiRun,he,hq,cut_complete l a r hv hc]

def penRun (q : Form × Char) := B004.penult q.1 == some q.2
def penSpec (q : Form × Char) : Prop := ∃ pre z, q.1 = pre ++ [q.2,z]

-- coverage: 1.1.65 | exactUpadha | Upadhā singles out precisely the one sound immediately before the final sound.
-- reading: 1.1.65 | exactUpadha | Kāśikā takes al to exclude a longer preceding constituent | One host of arbitrary length and one proposed sound | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactUpadha : RuleExact "1.1.65" penRun penSpec := by
  refine ⟨?_,⟨("pac".data,'a'),by decide⟩,⟨(['c'],'c'),by decide⟩⟩
  rintro ⟨w,c⟩
  change (B004.penult w == some c) = true ↔ ∃ l z, w = l ++ [c,z]
  rw [beq_iff_eq,B004.penult]
  constructor
  · intro h
    match e : w.reverse with
    | [] | [_] => simp [e] at h
    | z :: x :: l =>
      simp [e] at h
      subst x
      exact ⟨l.reverse,z,by simpa using congrArg List.reverse e⟩
  · rintro ⟨l,z,rfl⟩
    simp

/-- The lexical root masj and the particular augment num have identities
as well as a spelling. Generic payloads are the audible part of any
other designated element. The supplement at the end of the Kāśikā
gives masj the insertion point immediately before j. It is considered
only for num on that root. -/
inductive Host where
  | masj | other (w : Form)
  deriving Repr, DecidableEq

inductive Addition where
  | num | other (body : Form) (markers : List Sound)
  deriving Repr, DecidableEq

def Host.form : Host → Form
  | .masj => "masj".data
  | .other w => w

def Addition.bodyOf : Addition → Form
  | .num => ['n'] | .other b _ => b

def Addition.it : Addition → List Sound
  | .num => [.u,.m] | .other _ m => m

structure Insert where
  host : Host
  add : Addition
  proposed : Form

def insertRun (q : Insert) :=
  let w := q.host.form
  let body := q.add.bodyOf
  if q.host == .masj && q.add == .num then w.dropLast ++ body ++ ['j'] == q.proposed
  else q.add.it.contains .m && (lastV w).any fun c =>
    c.pre ++ c.v :: (body ++ c.post) == q.proposed

def insertSpec (q : Insert) : Prop :=
  .m ∈ q.add.it ∧
    ((q.host = .masj ∧ q.add = .num ∧ q.proposed = "masnj".data) ∨
    (¬ (q.host = .masj ∧ q.add = .num) ∧
      ∃ l a r, q.host.form = l ++ a :: r ∧ vowel a = true ∧ SilentCoda r ∧
        q.proposed = l ++ a :: (q.add.bodyOf ++ r)))

-- coverage: 1.1.47 | exactMit | Locate and perform m-it insertion on arbitrary hosts, including the exceptional position of num in masj.
-- reading: 1.1.47 | exactMit | Kāśikā with its masj supplement, giving the placement of augments and affixes alike | A prescribed addition with its it markers, lexical root and augment identities, and proposed result | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactMit : RuleExact "1.1.47" insertRun insertSpec := by
  refine ⟨?_,⟨⟨.masj,.num,"masnj".data⟩,by decide⟩,
    ⟨⟨.other "payas".data,.num,"payasn".data⟩,by decide⟩⟩
  intro q
  by_cases h : q.host = .masj ∧ q.add = .num
  · simp [insertRun,insertSpec,h.1,h.2,Addition.it]
    exact eq_comm
  simp only [insertRun, Bool.and_eq_true, beq_iff_eq,if_neg h,insertSpec]
  constructor
  · rintro ⟨hm,hv⟩
    refine ⟨by simpa using hm,Or.inr ⟨h,?_⟩⟩
    cases e : lastV q.host.form with
    | none => simp [e] at hv
    | some c =>
      obtain ⟨hw,ha,hc⟩ := cut_sound e
      exact ⟨_,_,_,hw,ha,hc,by symm; simpa [e] using hv⟩
  · rintro ⟨hm,⟨he,hf,_⟩ | ⟨_,l,a,r,hw,ha,hc,hv⟩⟩
    · exact False.elim (h ⟨he,hf⟩)
    · simp [hm,hw,cut_complete _ _ _ ha hc,hv]


/-! ### Disappearance and reference to a vanished affix

The occurrence under examination is an **expected** nonempty unit,
or there was no such unit. Its realized output may be chunked by
later operations. Affix flanks are material of that same affix on
either side of the affected occurrence. A disappearing inner s of
sīyuṭ therefore cannot stand in for the disappearance of the affix.
Words of a deletion prescription are inputs, distinct from the
designation being tested. They may be inapplicable to the event.

Suffix labels are arbitrary keys for upstream grammatical identities.
A condition can consult a set of such identities, or require a
sound. What 1.1.62 transmits is the former evidence. It does not
itself execute a separate rule which uses the evidence.
-/

inductive Origin where
  | affix (key : Nat) (left right : List Sound)
  | other
  deriving DecidableEq, Repr

structure Event where
  expected : Option (Origin × Elision.Form)
  output : List (List Sound)
  command : Elision.Loss

def absent (e : Event) := Elision.isLopa (e.expected.map Prod.snd) e.output.flatten

def unheard (e : Event) : Prop := ∀ piece ∈ e.output, ∀ x, x ∉ piece

theorem silent_iff (e : Event) : e.output.flatten = [] ↔ unheard e := by
  constructor
  · intro h p hp x hx
    have h' : x ∈ e.output.flatten := List.mem_flatten.mpr ⟨p,hp,hx⟩
    simp [h] at h'
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨p,hp,he⟩ := List.mem_flatten.mp hx
    exact h p hp x he

def disappearance (e : Event) : Prop :=
  (∃ origin sounds, e.expected = some (origin,sounds)) ∧ unheard e

def erased (k : Nat) (cmd : Elision.Loss) : Event :=
  ⟨some (.affix k [] [],⟨.s,[]⟩),[[]],cmd⟩

-- coverage: 1.1.60 | exactLopa | Every expected occurrence with no surviving sound is lopa, including non-affix loss, and an empty position alone fails.
-- reading: 1.1.60 | exactLopa | Kāśikā prasaktasya adarśanam, nonperception of something that was due | Expected occurrence and output chunks aligned with that very occurrence | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactLopa : RuleExact "1.1.60" absent disappearance := by
  refine ⟨?_,⟨⟨some (.other,⟨.y,[]⟩),[[],[]],.plain⟩,by decide⟩,
    ⟨⟨none,[],.plain⟩,by decide⟩⟩
  intro e
  rw [absent,Elision.isLopa_iff,silent_iff]
  cases h : e.expected <;> simp [disappearance,h]
  intro _
  exact ⟨_,_,rfl⟩

def vanished (e : Event) : Elision.Slot Nat :=
  if e.output.flatten.isEmpty then
    match e.expected with
    | some (.affix k [] [],old) => .elided e.command ⟨k,old⟩
    | _ => .vacant
  else .vacant

def whole (e : Event) (k : Nat) : Prop :=
  (∃ f, e.expected = some (.affix k [] [],f)) ∧ unheard e

theorem vanished_iff (e : Event) (d : Elision.Loss) (a : Elision.Term Nat) :
    vanished e = .elided d a ↔
      e.expected = some (.affix a.label [] [],a.form) ∧ unheard e ∧ e.command = d := by
  rw [← silent_iff]
  obtain ⟨k,f⟩ := a
  unfold vanished
  by_cases he : e.output.flatten = []
  · cases h : e.expected with
    | none => simp [he]
    | some p =>
      obtain ⟨o,g⟩ := p
      cases o with
      | other => simp [he]
      | affix _ l r => cases l <;> cases r <;> simp [he,and_assoc,and_left_comm,and_comm]
  · simp [he]

def nameRun (q : Event × Elision.Lumat) :=
  (vanished q.1).lumat == some q.2

def nameSpec (q : Event × Elision.Lumat) : Prop :=
  (∃ k, whole q.1 k) ∧ q.1.command = .named q.2

-- coverage: 1.1.61 | exactNames | The three names distinguish whole suffix losses by the expression which brought them about.
-- reading: 1.1.61 | exactNames | Kāśikā tadbhāvita reading, without mixing luk, ślu and lup or extending them to non-affixes | Event with affix boundaries and wording of the governing prescription, proposed name | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactNames : RuleExact "1.1.61" nameRun nameSpec := by
  refine ⟨?_,⟨(erased 3 (.named .shlu),.shlu),by decide⟩,
    ⟨(erased 3 (.named .shlu),.luk),by decide⟩⟩
  rintro ⟨e,n⟩
  rw [nameRun,beq_iff_eq,Elision.lumat_iff]
  simp only [vanished_iff,nameSpec,whole]
  constructor
  · rintro ⟨a,he,hx,hd⟩
    exact ⟨⟨_,⟨_,he⟩,hx⟩,hd⟩
  · rintro ⟨⟨k,⟨f,he⟩,hx⟩,hd⟩
    exact ⟨⟨k,f⟩,he,hx,hd⟩

inductive Need where
  | suffix (keys : List Nat)
  | phonetic (sound : Sound)

structure Test where
  event : Event
  need : Need
  locus : Elision.Scope
  witness : Nat

def testRun (q : Test) (scope : Elision.Scope) :=
  let slot := vanished q.event
  match q.need with
  | .suffix ks => (slot.condition scope).any fun k => k == q.witness && ks.contains k
  | .phonetic phone => slot.surface.contains phone

def evidence (q : Test) : Prop :=
  whole q.event q.witness ∧ ∃ ks, q.need = .suffix ks ∧ q.witness ∈ ks

def forbidden (q : Test) : Prop :=
  q.locus = .anga ∧ ∃ k, q.event.command = .named k

def retain (q : Test) := testRun q q.locus
def prevent (q : Test) := testRun q .other && !retain q

theorem retention (q : Test) (s : Elision.Scope) :
    testRun q s = true ↔ evidence q ∧
      (s = .other ∨ q.event.command = .plain) := by
  have hx : (vanished q.event).surface = [] := by
    unfold vanished
    split
    · split <;> rfl
    · rfl
  cases hn : q.need with
  | phonetic phone => simp [testRun,hn,hx,evidence]
  | suffix keys =>
    simp only [testRun,hn,evidence,whole]
    rw [← silent_iff]
    unfold vanished
    by_cases he : q.event.output.flatten = []
    · cases h : q.event.expected with
      | none => simp [he,Elision.Slot.condition,Elision.Slot.original,Elision.Slot.lumat]
      | some p =>
        obtain ⟨o,f⟩ := p
        cases o with
        | other => simp [he,Elision.Slot.condition,Elision.Slot.original,Elision.Slot.lumat]
        | affix k l r =>
          cases l <;> cases r <;> cases s <;> cases hcmd : q.event.command <;>
            simp [he,Elision.Slot.condition,Elision.Slot.original,Elision.Slot.lumat] <;>
              (intro hk; rw [hk])
    · simp [he,Elision.Slot.condition,Elision.Slot.original,Elision.Slot.lumat]

def retained (q : Test) : Prop := evidence q ∧ ¬ forbidden q

def partialEvent : Event := ⟨some (.affix 4 [] [.i,.y],⟨.s,[]⟩),[],.plain⟩

-- coverage: 1.1.62 | exactRetention | Whole-suffix lopa preserves exactly the relevant affix evidence subject to 1.1.63, with no sound restored.
-- reading: 1.1.62 | exactRetention | Kāśikā takes the repeated pratyaya to exclude partial loss and excludes purely phonetic causes | Affix identity and scope of a conditioned operation, its kind of dependence and proposed witness | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactRetention : RuleExact "1.1.62" retain retained := by
  refine ⟨?_,⟨⟨erased 4 .plain,.suffix [3,4],.anga,4⟩,by decide⟩,
    ⟨⟨partialEvent,.suffix [3,4],.anga,4⟩,by decide⟩⟩
  intro q
  rw [retain,retention]
  cases hs : q.locus <;> cases hc : q.event.command <;> simp [retained,forbidden,hs,hc]

def blocked (q : Test) : Prop := evidence q ∧ forbidden q

-- coverage: 1.1.63 | exactBlocking | The only affix evidence suppressed by the lumat prohibition is evidence for an aṅga effect after a named loss.
-- reading: 1.1.63 | exactBlocking | Kāśikā prohibits the otherwise licensed pratyayalakṣaṇa only for the affected aṅga | Same whole-suffix occurrence, dependent operation, locus and identity as for 1.1.62 | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactBlocking : RuleExact "1.1.63" prevent blocked := by
  refine ⟨?_,⟨⟨erased 4 (.named .lup),.suffix [4],.anga,4⟩,by decide⟩,
    ⟨⟨erased 4 (.named .lup),.suffix [4],.other,4⟩,by decide⟩⟩
  intro q
  rw [prevent,Bool.and_eq_true,retention,Bool.not_eq_true',← Bool.not_eq_true,
    exactRetention.iff_spec]
  unfold retained blocked
  simp
  exact Or.inl


/-! ### Cases in the wording of a rule

The syntax supplies occurrence identifiers. They can stand for sounds
or for larger expressions. For direction, a sequence is already parsed
at the level of the stated context and its operand. No material at
that level may intervene. A grammatical case used to express another
relation does not thereby become a directional instruction. For the
genitive we inspect the dependency graph for an independently fixed
governor, such as *upadhā* governing a root name.
-/

inductive Case where
  | gen | loc | abl | other
  deriving DecidableEq, Repr

structure Genitive where
  mentions : List (Nat × Case)
  bindings : List (Nat × Nat)
  proposed : Nat

def freeGen (q : Genitive) :=
  (q.mentions.filter (fun t => t.2 == .gen && !(q.bindings.map Prod.fst).contains t.1)).map
    Prod.fst

def genRun (q : Genitive) := (freeGen q).contains q.proposed

def genSpec (q : Genitive) : Prop :=
  (q.proposed,.gen) ∈ q.mentions ∧ ∀ head, (q.proposed,head) ∉ q.bindings

-- coverage: 1.1.49 | exactGenitive | An otherwise unbound genitive identifies a substituend. The test checks independent attachments for each occurrence.
-- reading: 1.1.49 | exactGenitive | Kāśikā's aniyata-yoga in a prescription admitting substitution, excluding relational genitives | Parsed mentions with cases, syntactic dependent-governor arcs expressing fixed relations, proposed substituend occurrence | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactGenitive : RuleExact "1.1.49" genRun genSpec := by
  refine ⟨?_,⟨⟨[(1,.gen),(2,.gen)],[(1,2)],2⟩,by decide⟩,
    ⟨⟨[(1,.gen),(2,.gen)],[(1,2)],1⟩,by decide⟩⟩
  intro q
  simp only [genRun,freeGen,List.contains_iff_mem,List.mem_map,List.mem_filter,
    Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨i,c⟩,⟨hm,hc,hn⟩,hi⟩
    change c = .gen at hc
    change i = q.proposed at hi
    subst c i
    exact ⟨hm,fun a ha => hn ⟨(_,a),ha,rfl⟩⟩
  · rintro ⟨hm,hn⟩
    refine ⟨(_, _),⟨hm,rfl,?_⟩,rfl⟩
    rintro ⟨⟨i,j⟩,h,e⟩
    change i = q.proposed at e
    subst i
    exact hn j h

structure Context where
  direction : Case
  units : List Nat
  reference : Nat
  operand : Nat

def neighbours (x y : Nat) : List Nat → Bool
  | a :: b :: xs => (a == x && b == y) || neighbours x y (b :: xs)
  | _ => false

def Adjacent (xs : List Nat) (x y : Nat) : Prop :=
  ∃ l r, xs = l ++ x :: y :: r

theorem adjacent_iff (xs : List Nat) (x y : Nat) :
    neighbours x y xs = true ↔ Adjacent xs x y := by
  constructor
  · induction xs with
    | nil => intro h; contradiction
    | cons a as ih =>
      cases as with
      | nil => intro h; contradiction
      | cons b bs =>
        simp only [neighbours,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
        rintro (⟨rfl,rfl⟩ | h)
        · exact ⟨[],bs,rfl⟩
        · obtain ⟨l,r,e⟩ := ih h
          exact ⟨a :: l,r,congrArg (a :: ·) e⟩
  · rintro ⟨l,r,rfl⟩
    induction l with
    | nil => simp [neighbours]
    | cons a l ih =>
      simp only [List.cons_append]
      generalize h : l ++ x :: y :: r = tail at ih ⊢
      cases tail with
      | nil => contradiction
      | cons b rest => simp [neighbours,ih]

def locRun (q : Context) :=
  q.direction == .loc && neighbours q.operand q.reference q.units

def locSpec (q : Context) : Prop :=
  q.direction = .loc ∧ Adjacent q.units q.operand q.reference

-- coverage: 1.1.66 | exactLocative | A locative context assigns the operation only to the occurrence immediately preceding it.
-- reading: 1.1.66 | exactLocative | Kāśikā reads nirdiṣṭa as requiring adjacency, ruling out an intervening unit | Contextual case and the already segmented sequence of occurrence identifiers with reference and proposed operand | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactLocative : RuleExact "1.1.66" locRun locSpec := by
  exact ⟨fun q => by simp [locRun,locSpec,adjacent_iff],
    ⟨⟨.loc,[2,4,3],4,2⟩,by decide⟩,⟨⟨.loc,[2,4,3],3,2⟩,by decide⟩⟩

def ablRun (q : Context) :=
  q.direction == .abl && neighbours q.reference q.operand q.units

def ablSpec (q : Context) : Prop :=
  q.direction = .abl ∧ Adjacent q.units q.reference q.operand

-- coverage: 1.1.67 | exactAblative | An ablative context assigns the operation only to the immediately following occurrence.
-- reading: 1.1.67 | exactAblative | Kāśikā carries nirdiṣṭa and its adjacency condition over to the ablative | Contextual case and the already segmented sequence of occurrence identifiers with reference and proposed operand | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactAblative : RuleExact "1.1.67" ablRun ablSpec := by
  exact ⟨fun q => by simp [ablRun,ablSpec,adjacent_iff],
    ⟨⟨.abl,[2,4,3],4,3⟩,by decide⟩,⟨⟨.abl,[2,4,3],4,2⟩,by decide⟩⟩


/-! ### Substitution extent

These are prescriptions of replacement, with a genitive substituend,
as distinct from an augment or an affix introduced in its own right.
The mode records whether the prescription acts on the term following
an ablative. The word in that relation has already been found. This
stage decides **extent** using the audible substitute before independent
phonological operations such as 1.1.51. The test checks the actual
intermediate result too. A nonempty word of one sound can have
the same spelling under all three extents.

Follow the Kāśikā under 1.1.53 for tātaṅ. Its ṅ blocks guṇa and
vṛddhi, so the multiple sounds of tāt make a whole replacement.
Otherwise the special ṅit instruction prevails over mere multiplicity.
Use the final and initial rules where a single location is to be
affected. These prescriptions do not adjudicate other independently
specified targets. The marker notation distinguishes Ś (SLP1 S)
from Ṅ (N), and both from their audible occurrences.
-/

open B004 (Citation pronounced)

inductive Frame where
  | independent | afterAblative
  deriving DecidableEq

structure Edit where
  frame : Frame
  word : Form
  text : Citation
  result : Form

def tatang : Citation := B004.bare "tAt" ++ [.marked 'N']

def limited (a : Citation) := a.contains (.marked 'N') && a != tatang

def allOf (a : Citation) :=
  !limited a && (1 < (pronounced a).length || a.contains (.marked 'S'))

def finalRun (q : Edit) :=
  q.frame == .independent && !allOf q.text &&
    !q.word.isEmpty && (q.word.dropLast ++ pronounced q.text == q.result)

def ngRun (q : Edit) := limited q.text && finalRun q

def initialRun (q : Edit) :=
  q.frame == .afterAblative && !allOf q.text &&
    !q.word.isEmpty && (pronounced q.text ++ q.word.tail == q.result)

def entireRun (q : Edit) :=
  !q.word.isEmpty && allOf q.text && (pronounced q.text == q.result)

def Ng (a : Citation) : Prop := B004.UnitSound.marked 'N' ∈ a ∧ a ≠ tatang

def Extended (a : Citation) : Prop :=
  (∃ x y rest, pronounced a = x :: y :: rest) ∨ B004.UnitSound.marked 'S' ∈ a

def SingleSite (a : Citation) : Prop :=
  Ng a ∨ (¬ Extended a)

def Last (q : Edit) : Prop :=
  ∃ l x, q.word = l ++ [x] ∧ q.result = l ++ pronounced q.text

def First (q : Edit) : Prop :=
  ∃ x r, q.word = x :: r ∧ q.result = pronounced q.text ++ r

theorem restricted_iff (a : Citation) : limited a = true ↔ Ng a := by
  simp [limited,Ng]

theorem entire_iff (a : Citation) :
    allOf a = true ↔ ¬ Ng a ∧ Extended a := by
  have many (f : Form) : 1 < f.length ↔ ∃ x y rest, f = x :: y :: rest := by
    match f with
    | [] | [_] | _ :: _ :: _ => simp
  simp only [allOf,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,restricted_iff,
    Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem,Extended,many]

theorem one_iff (a : Citation) : (!allOf a) = true ↔ SingleSite a := by
  rw [Bool.not_eq_true',← Bool.not_eq_true,entire_iff]
  unfold SingleSite
  by_cases h : Ng a <;> simp [h]

theorem last_iff (q : Edit) :
    ((!q.word.isEmpty) = true ∧ q.word.dropLast ++ pronounced q.text = q.result) ↔ Last q := by
  constructor
  · rintro ⟨hn,he⟩
    have h : q.word ≠ [] := by simpa using hn
    exact ⟨_,q.word.getLast h,(List.dropLast_concat_getLast h).symm,he.symm⟩
  · rintro ⟨l,x,hw,hr⟩
    simp [hw,hr]

theorem first_iff (q : Edit) :
    ((!q.word.isEmpty) = true ∧ pronounced q.text ++ q.word.tail = q.result) ↔ First q := by
  constructor
  · rintro ⟨hn,he⟩
    cases hw : q.word with
    | nil => simp [hw] at hn
    | cons x r => exact ⟨x,r,hw,by rw [hw] at he; exact he.symm⟩
  · rintro ⟨x,r,hw,hr⟩
    simp [hw,hr]

def finalSpec (q : Edit) : Prop :=
  q.frame = .independent ∧ SingleSite q.text ∧ Last q
def ngSpec (q : Edit) : Prop :=
  Ng q.text ∧ q.frame = .independent ∧ Last q
def initialSpec (q : Edit) : Prop :=
  q.frame = .afterAblative ∧ SingleSite q.text ∧ First q
def entireSpec (q : Edit) : Prop :=
  (∃ x r, q.word = x :: r) ∧ ¬ Ng q.text ∧ Extended q.text ∧ q.result = pronounced q.text

-- coverage: 1.1.52 | exactFinal | A single-site genitive replacement without an ablative frame replaces just the final sound and leaves the full prefix.
-- reading: 1.1.52 | exactFinal | Kāśikā default interpreted with 1.1.53–55, including zero replacement and the special final-site instruction | Genitive substituend, case frame, marked replacement and proposed intermediate output | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactFinal : RuleExact "1.1.52" finalRun finalSpec := by
  refine ⟨?_,⟨⟨.independent,"goRI".data,B004.bare "i","goRi".data⟩,by decide⟩,
    ⟨⟨.independent,"goRI".data,B004.bare "i",['i']⟩,by decide⟩⟩
  intro q
  simp only [finalRun,Bool.and_eq_true,beq_iff_eq,and_assoc,one_iff,last_iff,finalSpec]

-- coverage: 1.1.53 | exactNgit | Even a multiple-sound ṅit replacement occupies the final site, with tātaṅ excluded.
-- reading: 1.1.53 | exactNgit | Kāśikā gives ṅ force over multiplicity except where it serves guṇa and vṛddhi prohibition in tātaṅ | Genitive substituend, case frame and marker-resolved substitute, prior to separate sound changes | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactNgit : RuleExact "1.1.53" ngRun ngSpec := by
  refine ⟨?_,⟨⟨.independent,"mAtf".data,B004.bare "An" ++ [.marked 'N'],"mAtAn".data⟩,by decide⟩,
    ⟨⟨.independent,"hi".data,tatang,"htAt".data⟩,by decide⟩⟩
  intro q
  rw [ngRun,Bool.and_eq_true,restricted_iff,exactFinal.iff_spec]
  simp only [finalSpec,ngSpec,SingleSite]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.2⟩,fun h => ⟨h.1,h.2.1,Or.inl h.1,h.2.2⟩⟩

-- coverage: 1.1.54 | exactInitial | The single-site substitution affecting a term after an ablative replaces its first sound.
-- reading: 1.1.54 | exactInitial | Kāśikā interprets parasya through the ablative instruction, subject to whole substitution | Given the selected term and the controlling case frame, proposed replacement with markers and output | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactInitial : RuleExact "1.1.54" initialRun initialSpec := by
  refine ⟨?_,⟨⟨.afterAblative,"ana".data,B004.bare "I","Ina".data⟩,by decide⟩,
    ⟨⟨.afterAblative,"ana".data,B004.bare "I","anI".data⟩,by decide⟩⟩
  intro q
  simp only [initialRun,Bool.and_eq_true,beq_iff_eq,and_assoc,one_iff,first_iff,initialSpec]

-- coverage: 1.1.55 | exactEntire | More than one segment or ś as it triggers whole replacement, except for the special final force of ṅit.
-- reading: 1.1.55 | exactEntire | Kāśikā counts the audible substitute, thus also licensing one-sound śit and the exceptional multiple-sound tātaṅ | Target, replacement citation with identified markers and proposed output | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactEntire : RuleExact "1.1.55" entireRun entireSpec := by
  refine ⟨?_,⟨⟨.independent,"as".data,[.marked 'S',.said 'i'],['i']⟩,by decide⟩,
    ⟨⟨.independent,"as".data,[.said 'i'],['i']⟩,by decide⟩⟩
  intro q
  simp only [entireRun,Bool.and_eq_true,beq_iff_eq,entire_iff,entireSpec,and_assoc]
  cases h : q.word <;> simp <;> first | exact eq_comm | intro _ _; exact eq_comm


/-! ### The different kinds of sthānivad treatment

One replacement at a time. Grammatical tests are indexed by arbitrary
property identifiers. Segment tests are kept separate even when their
predicate happens to be extensionally true of both forms. For the
preceding operation we take the cause's and the two sites' positions
in the derivation before loss. A conditioned replacement can depend on
something after it or before it. For 1.1.59 the position of a trigger
identifies its occurrence, not merely its spelling. No assumption of
different source and replacement strings is needed.
-/

structure Properties where
  self : List Nat
  original : List Nat
  deriving DecidableEq

inductive Probe where
  | grammatical (key : Nat)
  | segment (key : Nat)
  deriving DecidableEq

structure Inheritance where
  labels : Properties
  test : Probe
  proposed : List Nat

def inheritedRun (q : Inheritance) :=
  let possible := q.labels.self ++ q.labels.original
  match q.test with
  | .segment _ => false
  | .grammatical k => possible.contains k && q.proposed == possible

def inheritedSpec (q : Inheritance) : Prop :=
  (∃ k, q.test = .grammatical k ∧
    (k ∈ q.labels.original ∨ k ∈ q.labels.self)) ∧
  q.proposed = q.labels.self ++ q.labels.original

-- coverage: 1.1.56 | exactInheritance | A grammatical test can use the original's properties in addition to the substitute's own, without extending this licence to segment tests.
-- reading: 1.1.56 | exactInheritance | Kāśikā on vat retains independent properties. The same treatment applies to express and inferred substitutions | One substitution with the two grammatical property lists and a test typed by dependence. The proposal is their joint evidence in self-first order | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactInheritance : RuleExact "1.1.56" inheritedRun inheritedSpec := by
  refine ⟨?_,⟨⟨⟨[5],[3]⟩,.grammatical 3,[5,3]⟩,by decide⟩,
    ⟨⟨⟨[5],[3]⟩,.segment 3,[5,3]⟩,by decide⟩⟩
  intro q
  cases ht : q.test <;> simp [inheritedRun,ht,inheritedSpec,or_comm]

inductive Work where
  | padaEnd | doubling | yLoss | accent | savarna | anusvara | lengthening | jash | car
  | other
  deriving DecidableEq

inductive Driver where
  | varac | ordinary
  deriving DecidableEq

structure Cause where
  kind : Driver
  site : Nat
  form : Form

structure Change where
  site : Nat
  old : Form
  now : Form
  cause : Option Cause

structure Earlier where
  change : Change
  operand : Nat
  jobs : List Work
  proposed : Form

def oneVowel (s : Form) := s.length == 1 && s.head?.any vowel

theorem oneVowel_iff (s : Form) :
    oneVowel s = true ↔ ∃ a, s = [a] ∧ vowel a = true := by
  match s with
  | [] | [_] | _ :: _ :: _ => simp [oneVowel]

def sourced (e : Change) :=
  e.cause.any fun c => e.site < c.site

def baseCase (q : Earlier) :=
  oneVowel q.change.old && sourced q.change && q.operand < q.change.site

def EarlierCase (q : Earlier) : Prop :=
  (∃ a, q.change.old = [a] ∧ vowel a = true) ∧
  (∃ c, q.change.cause = some c ∧ q.change.site < c.site) ∧
  q.operand < q.change.site

theorem base_iff (q : Earlier) : baseCase q = true ↔ EarlierCase q := by
  cases h : q.change.cause <;>
    simp [EarlierCase,baseCase,sourced,h,oneVowel_iff,and_assoc]

/-- In the Kāśikā's concluding qualification y loss, accent, and
lengthening are prohibitions specifically for a zero substitute.
*Vare* names a cause of the replacement, unlike *padānta* etc.,
which describe the operation under consideration. A job may fall
under more than one heading.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.58.htm -/
def excludedJob (empty : Bool) : Work → Bool
  | .other => false
  | .yLoss | .accent | .lengthening => empty
  | _ => true

def excepted (q : Earlier) :=
  q.change.cause.any (fun c => c.kind == .varac) ||
    q.jobs.any (excludedJob q.change.now.isEmpty)

def ExceptionCase (q : Earlier) : Prop :=
  (∃ c, q.change.cause = some c ∧ c.kind = .varac) ∨
  (∃ w ∈ q.jobs, w ∈ [Work.padaEnd,.doubling,.savarna,.anusvara,.jash,.car]) ∨
  (q.change.now = [] ∧ ∃ w ∈ q.jobs, w ∈ [Work.yLoss,.accent,.lengthening])

theorem excepted_iff (q : Earlier) : excepted q = true ↔ ExceptionCase q := by
  have jobs (w : Work) :
      excludedJob q.change.now.isEmpty w = true ↔
      w ∈ [Work.padaEnd,.doubling,.savarna,.anusvara,.jash,.car] ∨
        (q.change.now = [] ∧ w ∈ [Work.yLoss,.accent,.lengthening]) := by
    cases w <;> simp [excludedJob]
  have drv : q.change.cause.any (fun c => c.kind == .varac) = true ↔
      ∃ c, q.change.cause = some c ∧ c.kind = .varac := by
    cases h : q.change.cause <;> simp
  rw [excepted,Bool.or_eq_true,drv,List.any_eq_true,ExceptionCase]
  apply or_congr Iff.rfl
  simp only [jobs]
  constructor
  · rintro ⟨w,hm,h | ⟨e,h⟩⟩
    · exact Or.inl ⟨w,hm,h⟩
    · exact Or.inr ⟨e,w,hm,h⟩
  · rintro (⟨w,hm,h⟩ | ⟨e,w,hm,h⟩)
    · exact ⟨w,hm,Or.inl h⟩
    · exact ⟨w,hm,Or.inr ⟨e,h⟩⟩

def priorView (q : Earlier) :=
  if excepted q then q.change.now else q.change.old

def priorRun (q : Earlier) := baseCase q && !excepted q && priorView q == q.proposed

def priorSpec (q : Earlier) : Prop :=
  EarlierCase q ∧ ¬ ExceptionCase q ∧ q.change.old = q.proposed

def vetoRun (q : Earlier) := baseCase q && excepted q && priorView q == q.proposed

def vetoSpec (q : Earlier) : Prop :=
  EarlierCase q ∧ ExceptionCase q ∧ q.change.now = q.proposed

def exampleEdit : Change := ⟨3,['a'],[],some ⟨.ordinary,5,"at".data⟩⟩

-- coverage: 1.1.57 | exactEarlier | An edit of one vowel caused by what follows is seen in its original form for an operation on prior material outside 1.1.58.
-- reading: 1.1.57 | exactEarlier | Kāśikā takes parasmin as the cause and pūrvavidhau as the domain of this extension to segment-sensitive work | Single substitution, causal occurrence, ordered sites and headings of the operation under consideration | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactEarlier : RuleExact "1.1.57" priorRun priorSpec := by
  refine ⟨?_,⟨⟨exampleEdit,2,[.other],['a']⟩,by decide⟩,
    ⟨⟨exampleEdit,4,[.other],['a']⟩,by decide⟩⟩
  intro q
  rw [priorSpec,← base_iff,← excepted_iff]
  cases h : excepted q <;> simp [priorRun,priorView,h]

-- coverage: 1.1.58 | exactVeto | The listed prohibitions restore use of the actual substitute in the otherwise applicable preceding-operation case.
-- reading: 1.1.58 | exactVeto | Kāśikā includes varac as cause and limits the y-loss, accent and lengthening prohibitions to lopa. Doubling here is phonetic | Change including the actual result, causal and operand positions and all applicable operation headings | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactVeto : RuleExact "1.1.58" vetoRun vetoSpec := by
  refine ⟨?_,⟨⟨exampleEdit,1,[.accent],[]⟩,by decide⟩,
    ⟨⟨{exampleEdit with now := ['i']},1,[.accent],['i']⟩,by decide⟩⟩
  intro q
  rw [vetoSpec,← base_iff,← excepted_iff]
  cases h : excepted q <;> simp [vetoRun,priorView,h]

/-- A temporary look at the original, with the overt result once
again available after copying. The operation of actually selecting
which syllables to reduplicate is governed by separate rules. -/
structure Copy where
  change : Change
  trigger : Nat
  during : Form
  afterwards : Form

def copyStep (e : Change) (trigger : Nat) : Option (Form × Form) := do
  let c ← e.cause
  if oneVowel e.old && e.site < c.site && trigger == c.site && c.form.head?.any vowel
  then some (e.old,e.now) else none

def copyRun (q : Copy) :=
  copyStep q.change q.trigger == some (q.during,q.afterwards)

def copySpec (q : Copy) : Prop :=
  (∃ a, q.change.old = [a] ∧ vowel a = true) ∧
  (∃ c a rest, q.change.cause = some c ∧ q.change.site < c.site ∧
    q.trigger = c.site ∧ c.form = a :: rest ∧ vowel a = true) ∧
  q.change.old = q.during ∧ q.change.now = q.afterwards

-- coverage: 1.1.59 | exactCopy | The original vowel is available during reduplication triggered by the same following vowel-initial element, then the substitute resumes.
-- reading: 1.1.59 | exactCopy | Kāśikā's temporary rūpātideśa for reduplication alone, as distinct from phonetic doubling | Change, vowel or affix causing the change, occurrence causing reduplication and proposed pair of views | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactCopy : RuleExact "1.1.59" copyRun copySpec := by
  refine ⟨?_,⟨⟨exampleEdit,5,['a'],[]⟩,by decide⟩,
    ⟨⟨exampleEdit,6,['a'],[]⟩,by decide⟩⟩
  intro q
  cases h : q.change.cause with
  | none => simp [copySpec,copyRun,copyStep,h]
  | some c =>
    cases h' : c.form <;>
      simp [copySpec,copyRun,copyStep,h,h',oneVowel_iff,and_assoc]


/-! ### Sound citations

The two Ṇ markers in the Māheśvara sequence are distinct occurrences.
For aṇ here we need the second. Speech units below include exact
timing (in half-mātrās), accent and nasality. Thus same duration
does not force the two tokens to be identical. The relation for
homogeneity takes the joint ṛ and ḷ convention. The classifier
compares the supplied sounds and does not establish which variants
of a language are independently pronounceable.
-/

structure Phone where
  sound : Sound
  time : Nat
  tone : B200.Accent := .udatta
  nasal : Bool := false
  deriving DecidableEq

def kindred (x y : Phone) : Prop :=
  let src := Initial.liquidRepresentative x.sound
  let dst := Initial.liquidRepresentative y.sound
  Initial.place src = Initial.place dst ∧ Initial.effort src = Initial.effort dst ∧
    Initial.consonant src = Initial.consonant dst

theorem kindred_iff (x y : Phone) :
    Initial.savarnaWithVarttika x.sound y.sound = true ↔ kindred x y :=
  Initial.savarna_iff _ _

inductive Use where
  | citation | affix
  deriving DecidableEq

/-- Either side can carry the t specification. These record the
resolved boundary sounds of the citation in the grammatical text,
rather than the neighbors of the candidate in a derived word. -/
structure Mention where
  item : Phone
  role : Use
  it : List Sound
  left : Option Sound
  right : Option Sound
  candidate : Phone

def tapara (q : Mention) := q.left == some .t || q.right == some .t

def familyRun (q : Mention) :=
  !tapara q && q.role != .affix &&
    ((decode .a 6).contains q.item.sound || q.it.contains .u) &&
    Initial.savarnaWithVarttika q.item.sound q.candidate.sound

def familySpec (q : Mention) : Prop :=
  q.left ≠ some .t ∧ q.right ≠ some .t ∧ q.role = .citation ∧
    (q.item.sound ∈ [Sound.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au,.h,.y,.v,.r,.l] ∨
      .u ∈ q.it) ∧ kindred q.item q.candidate

def cite (src dst : Sound) (t u : Nat) : Mention :=
  ⟨⟨src,t,.udatta,false⟩,.citation,[],none,none,⟨dst,u,.anudatta,false⟩⟩

-- coverage: 1.1.69 | exactFamily | A non-affix citation of aṇ or an u-marked unit takes its homogeneous sounds, including itself, outside the t-bounded case.
-- reading: 1.1.69 | exactFamily | Kāśikā uses the second Ṇ and treats 1.1.70 as independent. Homogeneity includes the ṛ and ḷ convention | Analyzed sound mentions with markers and t boundaries, affix role and a proposed sound | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactFamily : RuleExact "1.1.69" familyRun familySpec := by
  refine ⟨?_,⟨{cite .k .gh 1 1 with it := [.u]},by decide⟩,
    ⟨{cite .u .u 2 4 with role := .affix},by decide⟩⟩
  intro q
  have eq : decode .a 6 =
      [.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au,.h,.y,.v,.r,.l] := by decide
  have hrole : (q.role != .affix) = true ↔ q.role = .citation := by
    cases h : q.role <;> decide
  simp only [familyRun,familySpec,tapara,eq,Bool.and_eq_true,hrole,
    Bool.not_eq_true',← Bool.not_eq_true,Bool.or_eq_true,not_or,beq_iff_eq,
    List.contains_iff_mem,kindred_iff,and_assoc]

def timedRun (q : Mention) :=
  tapara q && q.item.time == q.candidate.time &&
    Initial.savarnaWithVarttika q.item.sound q.candidate.sound

def timedSpec (q : Mention) : Prop :=
  (q.left = some .t ∨ q.right = some .t) ∧
    kindred q.item q.candidate ∧ q.candidate.time = q.item.time

-- coverage: 1.1.70 | exactDuration | The t specification on either side gives exactly homogeneous sounds of equal duration with no requirement that the cited sound belong to aṇ.
-- reading: 1.1.70 | exactDuration | Kāśikā's independent vidhi, with both analyses of tapara and no aṇ anuvṛtti | Resolved technical t positions, source and proposed sounds with exact durations | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactDuration : RuleExact "1.1.70" timedRun timedSpec := by
  refine ⟨?_,⟨{cite .k .gh 1 1 with left := some .t},by decide⟩,
    ⟨{cite .a .a 2 4 with right := some .t},by decide⟩⟩
  intro q
  simp only [timedRun,timedSpec,tapara,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,kindred_iff]
  exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.symm⟩,fun h => ⟨⟨h.1,h.2.2.symm⟩,h.2.1⟩⟩

/-! ### Abbreviation by two endpoints

A known series has items and optional stand-alone markers, the latter
as in the sound series. An affix is itself an item. Its last taught
letter, if it, can delimit the abbreviation. This includes auṭ in
suṭ and rejects the initial ṭ of ṭā as a stop. Start and stop
**positions** are supplied to distinguish different possible readings
of a repeated opening sound or marker. The candidate can be an entire
affix with all its original markers.
-/

inductive Entry where
  | item (name : Citation)
  | delimiter (it : Char)
  deriving DecidableEq

def payload : Entry → Option Citation
  | .item c => some c | _ => none

def stop : Entry → Option Char
  | .delimiter m => some m
  | .item c => match c.getLast? with
    | some (.marked m) => some m
    | _ => none

structure Range where
  series : List Entry
  first : Nat
  last : Nat
  opening : Citation
  closing : Char
  candidate : Citation

def rangeRun (q : Range) :=
  q.series[q.first]? == some (.item q.opening) &&
    (q.series[q.last]?.bind stop == some q.closing) &&
    (((q.series.take (q.last+1)).drop q.first).filterMap payload).contains q.candidate

def Closes (q : Range) : Prop :=
  q.series[q.last]? = some (.delimiter q.closing) ∨
    ∃ pre, q.series[q.last]? = some (.item (pre ++ [.marked q.closing]))

def rangeSpec (q : Range) : Prop :=
  q.series[q.first]? = some (.item q.opening) ∧ Closes q ∧
    ∃ i, q.first ≤ i ∧ i ≤ q.last ∧ q.series[i]? = some (.item q.candidate)

theorem stop_iff (q : Range) : q.series[q.last]?.bind stop = some q.closing ↔ Closes q := by
  unfold Closes
  constructor
  · cases e : q.series[q.last]? with
    | none => intro h; contradiction
    | some x =>
      cases x with
      | delimiter m => simp [stop]
      | item c =>
        cases he : c.getLast? with
        | none => simp [stop,he]
        | some s =>
          cases s with
          | said a => simp [stop,he]
          | marked a =>
            simp [stop,he]
            intro h
            subst a
            have hc : c ≠ [] := by intro h; simp [h] at he
            rw [List.getLast?_eq_getLast hc,Option.some.injEq] at he
            exact ⟨c.dropLast,by rw [← he,List.dropLast_concat_getLast]⟩
  · rintro (h | ⟨l,h⟩) <;> simp [h,stop]

def suSeries := B004.nominalStart.map Entry.item

-- coverage: 1.1.71 | exactRange | A chosen opening item and terminal it denote the opening and all intervening items, including the item bearing a terminal marker.
-- reading: 1.1.71 | exactRange | Kāśikā includes sound and affix series, requiring an actual terminal marker rather than an initial or internal it | Ordered teaching with standalone markers distinguished, proposed endpoint positions and cited names, proposed member | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactRange : RuleExact "1.1.71" rangeRun rangeSpec := by
  refine ⟨?_,⟨⟨suSeries,0,4,B004.su,'w',B004.aut⟩,by decide⟩,
    ⟨⟨suSeries,0,6,B004.su,'w',B004.shas⟩,by decide⟩⟩
  intro q
  simp only [rangeRun,rangeSpec,Bool.and_eq_true,beq_iff_eq,stop_iff,
    List.contains_iff_mem,List.mem_filterMap,mem_slice_iff,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨e,⟨i,hi,hj,he⟩,h⟩
    cases e with
    | delimiter _ => contradiction
    | item name =>
      have hx : name = q.candidate := Option.some.inj h
      subst name
      exact ⟨i,hi,Nat.le_of_lt_succ hj,he⟩
  · rintro ⟨i,hi,hj,he⟩
    exact ⟨_,⟨i,hi,Nat.lt_succ_of_le hj,he⟩,rfl⟩


/-! ### Three independent grounds for vṛddha

Use the main sūtra reading of 1.1.73, irrespective of how a vowel
arose. The separate supplementary proposal for optional designation
of a proper name and the treatment of compound gotras are distinct
from this first-vowel criterion. A positive lexical answer at 1.1.74
is possible without testing any first vowel. Use the geographical
interpretation of 1.1.75, hence an actual denotation and location,
not the school of the speaker.
-/

def ac (x : Phone) := (decode .a 4).contains x.sound

def starts (test : Phone → Bool) (w : List Phone) := (w.find? ac).any test

def InitialVowel (w : List Phone) (test : Phone → Prop) : Prop :=
  ∃ a l r, w = l ++ a :: r ∧ (∀ x ∈ l, x.sound ∉ decode .a 4) ∧
    a.sound ∈ decode .a 4 ∧ test a

theorem starts_iff (w : List Phone) (test : Phone → Bool) (description : Phone → Prop)
    (h : ∀ a, test a = true ↔ description a) :
    starts test w = true ↔ InitialVowel w description := by
  have hn (x : Phone) : (!ac x) = true ↔ x.sound ∉ decode .a 4 := by
    simp [ac]
  constructor
  · intro hs
    cases he : w.find? ac with
    | none => simp [starts,he] at hs
    | some a =>
      have ht : test a = true := by simpa [starts,he] using hs
      obtain ⟨ha,l,r,hw,hl⟩ := List.find?_eq_some_iff_append.mp he
      exact ⟨a,l,r,hw,fun x hx => (hn x).mp (hl x hx),by simpa [ac] using ha,(h a).mp ht⟩
  · rintro ⟨a,l,r,hw,hl,ha,ht⟩
    have he : w.find? ac = some a :=
      List.find?_eq_some_iff_append.mpr ⟨by simpa [ac] using ha,
        l,r,hw,fun x hx => (hn x).mpr (hl x hx)⟩
    simp [starts,he,h,ht]

def gradeRun := starts (fun x => x.time == 4 &&
  (x.sound == .a || (decode .ai 4).contains x.sound))

def gradeSpec (w : List Phone) : Prop :=
  InitialVowel w (fun x => x.time = 4 ∧ (x.sound = .a ∨ x.sound = .ai ∨ x.sound = .au))

def phone (sym : Sound) (time : Nat) : Phone := { sound := sym, time := time }

-- coverage: 1.1.73 | exactVrddha | A word has the first-vowel ground for vṛddha exactly when its earliest vowel is two-mātrā ā, ai or au.
-- reading: 1.1.73 | exactVrddha | Kāśikā on the main sūtra, using vṛddhi from 1.1.1 with the timing restriction, independently of additional lexical grounds | Complete sound sequence with durations in half-mātrās, tone and nasality | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactVrddha : RuleExact "1.1.73" gradeRun gradeSpec := by
  refine ⟨?_,⟨[phone .«ś» 1,phone .a 4],by decide⟩,
    ⟨[phone .s 1,phone .a 2,phone .bh 1,phone .a 4],by decide⟩⟩
  apply fun w => starts_iff w _ _ ?_
  intro x
  have ht : decode .ai 4 = [.ai,.au] := by decide
  simp [ht]

/-- Recite the twelve underlying forms of the tyadādi section of
the sarvādi list in SLP1, restoring the indicatory u of the lexical
honorific. The citation is a lexicon entry, so the homophonous
unmarked participle does not enter. Compare the whole group under
1.1.27 and the Nyāsa on why this is not a test for an initial member.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.27.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.74.htm -/
def lexicalCode (stem : List Panini.Context.Letter) : Citation :=
  let sounds := stem.map (fun x => B175.code x.base)
  sounds.map B004.UnitSound.said ++
    (if sounds = "Bavat".data then [.marked 'u'] else [])

def pronounRun (w : Citation) := B004.tyadadi.contains w

def pronounSpec (w : Citation) : Prop :=
  ∃ stem ∈ Panini.Context.tyadadi, lexicalCode stem = w

-- coverage: 1.1.74 | exactTyadadi | All twelve tyadādi entries are vṛddha as whole lexical items, including marked bhavatu and excluding bare bhavat.
-- reading: 1.1.74 | exactTyadadi | Kāśikā and Nyāsa suspend the initial-vowel construction here. The list is the tail of sarvādi from tyad through kim | Analyzed lexical citation with it identity as taught, without any assumption of membership | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
-- connects: Panini.Context | Panini.Batch.B004 | exactTyadadi | Recoding the whole underlying group with the honorific marker gives exactly the independent marked-entry inventory.
theorem exactTyadadi : RuleExact "1.1.74" pronounRun pronounSpec := by
  refine ⟨?_,⟨B004.honorific,by decide⟩,⟨B004.bare "Bavat",by decide⟩⟩
  have hp : (Panini.Context.tyadadi.map lexicalCode).Perm B004.tyadadi := by
    iterate 10 apply List.Perm.cons
    exact List.Perm.swap _ _ []
  intro w
  rw [pronounRun,List.contains_iff_mem,← hp.mem_iff,List.mem_map]
  rfl

structure Place where
  name : List Phone
  region : B004.Region
  denotation : B004.Sense

def eastRun (q : Place) :=
  q.region == .east && q.denotation == .territory &&
    starts (fun x => (decode .e 3).contains x.sound) q.name

def eastSpec (q : Place) : Prop :=
  InitialVowel q.name (fun x => x.sound = .e ∨ x.sound = .o) ∧
    q.region = .east ∧ q.denotation = .territory

-- coverage: 1.1.75 | exactEast | Only an eastern place denotation with e or o as its first vowel gains this additional vṛddha licence.
-- reading: 1.1.75 | exactEast | Kāśikā and Nyāsa construe prācām geographically, excluding rivers as such, and restore the initial-vowel test | Complete name and independent geographical region and denotation of its referent | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactEast : RuleExact "1.1.75" eastRun eastSpec := by
  refine ⟨?_,⟨⟨[phone .g 1,phone .o 4],.east,.territory⟩,by decide⟩,
    ⟨⟨[phone .g 1,phone .o 4],.east,.river⟩,by decide⟩⟩
  intro q
  have ht : decode .e 3 = [.e,.o] := by decide
  rw [eastRun,eastSpec,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,
      starts_iff _ _ (fun x => x.sound = .e ∨ x.sound = .o) (by simp [ht])]
  exact and_comm


/-! ### The restriction on shortening

The Nyāsa considers the shared guttural component and excludes short
a. Of the short ik candidates, i shares the palatal component and u
the labial component. This is a choice of short vowel, not an
injunction to shorten. Other durations do not enter. The output is
quality with duration. Accent and nasalization are not prescribed
by this restriction.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.48.htm
-/

structure Shortening where
  input : Sound
  timeRequested : Nat
  proposed : Sound
  duration : Nat

def secondaryPlace : Initial.Place → Option Initial.Place
  | .throatPalate => some .palate
  | .throatLips => some .lips
  | _ => none

def selectShort (sym : Sound) : List Sound :=
  if (decode .e 4).contains sym then
    (decode .i 2).filter (fun dst => secondaryPlace (Initial.place sym) == some (Initial.place dst))
  else []

def shortRun (q : Shortening) :=
  q.timeRequested == 2 && q.duration == q.timeRequested &&
    (selectShort q.input).contains q.proposed

def shortSpec (q : Shortening) : Prop :=
  q.timeRequested = 2 ∧ q.duration = 2 ∧
    (((q.input = .e ∨ q.input = .ai) ∧ q.proposed = .i) ∨
     ((q.input = .o ∨ q.input = .au) ∧ q.proposed = .u))

-- coverage: 1.1.48 | exactShort | Shortening e or ai selects short i, and shortening o or au selects short u, with no general substitution of a.
-- reading: 1.1.48 | exactShort | Kāśikā and Nyāsa take ik as a restriction and choose the closest available component rather than positional pairing | A separately required duration, input quality and proposed output quality and duration, counted in half-mātrās | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.48.htm
theorem exactShort : RuleExact "1.1.48" shortRun shortSpec := by
  refine ⟨?_,⟨⟨.ai,2,.i,2⟩,by decide⟩,⟨⟨.au,2,.a,2⟩,by decide⟩⟩
  have e (sym : Sound) :
      selectShort sym = if sym = .e ∨ sym = .ai then [.i]
        else if sym = .o ∨ sym = .au then [.u] else [] := by
    cases sym <;> decide +kernel
  intro q
  by_cases ht : q.timeRequested = 2
  · cases hs : q.input <;> simp [shortSpec,shortRun,e,ht,hs]
  · simp [shortSpec,shortRun,ht]

/-! ### What a cited word denotes

Alongside the ordinary and technical readings we allow the Kāśikā's
explicitly marked supplements. The input mode is part of the analysis
of the prescription. In particular a lexical synonym is a different
word with the same denotation, a particular has a strictly subordinate
denotation, and a technical designation ranges over its bearers.
Each lexical sense has an arbitrary concept number. Ancestors encode
proper more general concepts. This avoids assuming a finite dictionary.
The special allowance for mīna belongs to the jhit reading of matsya.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.68.htm
-/

inductive Mode where
  | literal | technical (name : Nat) | sit | pit | jit | jhit
  deriving DecidableEq

structure Word where
  shape : Form
  concept : Nat
  ancestors : List Nat
  names : List Nat

structure WordTest where
  mode : Mode
  cited : Word
  proposed : Word

inductive Link where
  | self | synonym | particular | designation | mina
  deriving DecidableEq

def modes : Mode → List Link
  | .literal => [.self]
  | .technical _ => [.designation]
  | .sit => [.particular]
  | .pit => [.self,.synonym,.particular]
  | .jit => [.synonym]
  | .jhit => [.self,.particular,.mina]

def wordMatch (q : WordTest) : Link → Bool
  | .self => q.cited.shape == q.proposed.shape
  | .synonym => q.cited.shape != q.proposed.shape && q.cited.concept == q.proposed.concept
  | .particular => q.proposed.ancestors.contains q.cited.concept
  | .designation => match q.mode with
    | .technical n => q.proposed.names.contains n
    | _ => false
  | .mina => q.cited.shape == "matsya".data && q.proposed.shape == "mIna".data &&
      q.cited.concept == q.proposed.concept

def wordRun (q : WordTest) := (modes q.mode).any (wordMatch q)

def wordSpec (q : WordTest) : Prop :=
  (q.mode ∈ [Mode.literal,.pit,.jhit] ∧ q.cited.shape = q.proposed.shape) ∨
  (q.mode ∈ [Mode.pit,.jit] ∧ q.cited.shape ≠ q.proposed.shape ∧
    q.cited.concept = q.proposed.concept) ∨
  (q.mode ∈ [Mode.sit,.pit,.jhit] ∧ q.cited.concept ∈ q.proposed.ancestors) ∨
  (∃ n, q.mode = .technical n ∧ n ∈ q.proposed.names) ∨
  (q.mode = .jhit ∧ q.cited.shape = "matsya".data ∧ q.proposed.shape = "mIna".data ∧
    q.cited.concept = q.proposed.concept)

def fire : Word := ⟨"agni".data,1,[],[]⟩

-- coverage: 1.1.68 | exactWord | An ordinary word denotes its own form, a technical designation its bearers, with separate marked synonym and particular readings.
-- reading: 1.1.68 | exactWord | Kāśikā including the s, p, j and jh supplements and its mīna exception to the matsya restriction | The citation mode, word forms, lexical senses and their strict superordinates, plus the proposed word's independently assigned designations | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactWord : RuleExact "1.1.68" wordRun wordSpec := by
  refine ⟨?_,⟨⟨.literal,fire,fire⟩,by decide⟩,
    ⟨⟨.literal,fire,⟨"pAvaka".data,1,[],[]⟩⟩,by decide⟩⟩
  intro q
  cases hm : q.mode <;> simp [wordRun,wordSpec,wordMatch,modes,hm,or_assoc,and_assoc]

end Panini.Certified.Technical

