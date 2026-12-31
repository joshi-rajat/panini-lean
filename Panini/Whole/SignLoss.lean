import Panini.Whole.PastContext
import Panini.Whole.Agreement
import Panini.Certified.PastStems
import Panini.Certified.RootChanges
import Panini.Certified.Absolutives
import Panini.Certified.AugmentChoices

/-!
# Active third plural luṅ, the two pā entries and the two dhā stems

Start with an ordinary unprefixed agent use in the active series, an
external third-person controller with a raw count, the dates and particle
links of PastContext, and a possibly occupied vikaraṇa slot. Only the
luṅ projection of those histories is requested, even where laṅ is also
possible. The seven lexical entries below are already disambiguated.
They carry their normalized root shape at the ordinary sic branch.
We assume the prescribed series is available and exclude causatives,
Vedic usage, other replacements of cli and lexical overrides outside
these entries. The time and māṅ conventions are those of PastContext.

The output keeps the aṅga and formative separate in SLP1, with the
technical personal ending. A surviving sic has its marker-free s. The
two augment sites of 7.2.73 are both visible. A lost sic has no site
for them, but its grammatical history can still trigger jus. Stop
before other stem and ending operations, retroflexion, sandhi or
surface spelling. In particular no claim of a spoken final jhi or jus.

Kāśikā on the occupied place and the general substitute
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.43.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.44.htm
Kāśikā distinguishes pā of pibati from pā of pāti. Nyāsa on 78
distinguishes dheṭ from dhāñ even after ā substitution and identifies
the augments on the retained branch.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.77.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.78.htm
The niyama in 110 applies only to the lost sic of 109. Compare
asthuḥ and abhūvan. The audible branch has no exposed-ā condition.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.109.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.110.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.73.htm
The initial a is suppressed under linked māṅ.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.71.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.74.htm
-/

namespace Panini.Whole.SignLoss
open Batch Certified

inductive Entry where
  | stand | be | drink | guard | smell | dhet | place
  deriving DecidableEq

def Entry.source : Entry → RootChanges.SicRoot
  | .stand => .stha
  | .be => .bhu
  | .drink => .paDrink
  | .guard => .paProtect
  | .smell => .ghra
  | .dhet => .dhet
  | .place => .otherGhu

def Entry.key : Entry → String
  | .stand => "sthā"
  | .be => "bhū"
  | .drink => "pā.drink"
  | .guard => "pā.protect"
  | .smell => "ghrā"
  | .dhet => "dheṭ"
  | .place => "ḍudhāñ"

def Entry.host : Entry → PastContext.Host
  | .stand => ⟨.p .s,[.p .th,.aa]⟩
  | .be => ⟨.p .bh,[.uu]⟩
  | .drink | .guard => ⟨.p .p,[.aa]⟩
  | .smell => ⟨.p .gh,[.p .r,.aa]⟩
  | .dhet | .place => ⟨.p .dh,[.aa]⟩

def Entry.phones (r : Entry) := r.host.first :: r.host.tail
def Entry.slp (r : Entry) := r.phones.map PastContext.code
def Entry.text (r : Entry) :=
  (Integration.Nasal.spell (r.phones.map Grammar.Phonemes.from126)).toList

def Entry.spelling : Entry → PastStems.Spelling
  | .stand => .vocalized [.c "s",.c "th"] .longA []
  | .be => .vocalized [.c "bh"] .longU []
  | .drink | .guard => .vocalized [.c "p"] .longA []
  | .smell => .vocalized [.c "gh",.c "r"] .longA []
  | .dhet | .place => .vocalized [.c "dh"] .longA []

structure Input where
  entry : Entry
  count : Nat
  time : Tense.Calendar
  event : Nat := 0
  words : List PastContext.Token := []
  current : Option PastStems.Marker := none

def context (x : Input) : PastContext.Input :=
  ⟨x.event,x.words,x.time,fun _ => x.entry.host⟩

def Linked (x : Input) :=
  ∃ l r, x.words = l ++ PastContext.Token.mang x.event :: r

def Domain (x : Input) :=
  3 ≤ x.count ∧ (Linked x ∨ (Tense.Past x.time ∧ ¬ Tense.Earlier x.time)) ∧ x.current = none

def next (x : Input) : PastStems.Following :=
  if (PastContext.select (context x)).contains .aorist then .lung .para .third .pl
  else .other "outside the luṅ projection"

def seed (x : Input) : PastStems.Input :=
  {root := .lex x.entry.key, form := x.entry.spelling, current := x.current,
   gana := match x.entry with | .guard => .ad | .place => .hu | _ => .bhu,
   next := next x}

def inserted (x : Input) := PastStems.trial (seed x) .cli

def replacement (x : Input) :=
  let w := (inserted x).out
  PastStems.trial {(seed x) with root := w.source, current := some w.slot, next := w.next} .sic

def available (x : Input) :=
  Agreement.counted x.count .parasmai (Agreement.make .parasmai .prathama .bahu) &&
  PastStems.run PastStems.cli (inserted x) &&
  PastStems.run PastStems.sic (replacement x)

private theorem put (x : PastStems.Input) (m : PastStems.Marker) :
    PastStems.Gives (PastStems.trial x m) m := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- connects: Panini.Whole.PastContext | Panini.Certified.PastStems | available_iff | Date or prohibitive selection supplies the luṅ environment at the same vacant slot where cli is inserted and replaced.
theorem available_iff (x : Input) : available x = true ↔ Domain x := by
  have tense : PastStems.Lung (seed x) ↔
      Linked x ∨ (Tense.Past x.time ∧ ¬ Tense.Earlier x.time) := by
    change (∃ v p n, next x = .lung v p n) ↔ PastContext.Licensed (context x) .aorist
    rw [← PastContext.select_iff]
    by_cases h : PastContext.Kind.aorist ∈ PastContext.select (context x) <;> simp [next,h]
  have first : PastStems.Gives (inserted x) .cli := put _ _
  have last : PastStems.Gives (replacement x) .sic := put _ _
  rw [available,Bool.and_eq_true,Bool.and_eq_true,Agreement.count_iff,
    PastStems.exactCli.iff_spec,PastStems.exactSic.iff_spec,
    PastStems.Cli,PastStems.Sic,PastStems.Replacing,and_iff_left first,and_iff_left last]
  change ((3 ≤ x.count ∧ PastStems.Lung (seed x) ∧ x.current = none) ∧
    PastStems.Lung (seed x) ∧ some PastStems.Marker.cli = some .cli) ↔ _
  rw [tense,Domain]
  exact ⟨And.left,fun h => ⟨h,h.2.1,rfl⟩⟩

def augmented (x : Input) :=
  PastContext.edit (PastContext.prepare (context x) .aorist) == some .short

theorem augmented_iff (x : Input) : augmented x = true ↔ ¬ Linked x := by
  have consonant : x.entry.host.first.vowel = false := by cases x.entry <;> decide
  rw [augmented,beq_iff_eq,PastContext.edit_iff]
  change (PastContext.prohibit (context x) = false ∧ x.entry.host.first.vowel = false) ↔ _
  rw [and_iff_left consonant,← Bool.not_eq_true,PastContext.prohibit_iff]
  rfl

/-! The elective test can both add loss (ghrā) and relax an inherited
obligation (dheṭ). Absence of both grants leaves the audible sign. -/

def query (x : Input) (op : RootChanges.Operation) : RootChanges.Sic :=
  ⟨x.entry.source,
   match (seed x).gana with | .hu => .juhotyadi | .ad => .adadi | _ => .other,
   if (replacement x).out.slot == .sic then .sic else .other,
   ⟨.parasmai,.prathama,.pl⟩,op⟩

def offer (x : Input) : B063.Sic → Bool
  | .luk => RootChanges.sicRun .basic (query x .luk) ||
      RootChanges.sicRun .elective (query x .luk)
  | .audible => RootChanges.sicRun .elective (query x .retain) ||
      !RootChanges.sicRun .basic (query x .luk)

def Permit (r : Entry) : B063.Sic → Prop
  | .luk => r ≠ .guard
  | .audible => r = .guard ∨ r = .smell ∨ r = .dhet

theorem offer_iff (x : Input) (s : B063.Sic) : offer x s = true ↔ Permit x.entry s := by
  have base : RootChanges.sicRun .basic (query x .luk) = true ↔
      x.entry = .stand ∨ x.entry = .be ∨ x.entry = .drink ∨
      x.entry = .dhet ∨ x.entry = .place := by
    rw [RootChanges.exactSic.iff_spec]
    cases h : x.entry <;>
      simp [RootChanges.sicBase,RootChanges.ghu,query,h,Entry.source,replacement,
        PastStems.trial,PastStems.execute,PastStems.shape]
  have choice (op : RootChanges.Operation) (h : op = .luk ∨ op = .retain) :
      RootChanges.sicRun .elective (query x op) = true ↔
      x.entry = .smell ∨ x.entry = .dhet := by
    rw [RootChanges.exactSicChoice.iff_spec]
    change (RootChanges.Suffix.sic = .sic ∧ RootChanges.Pada.parasmai = .parasmai ∧
      (x.entry.source = .ghra ∨ x.entry.source = .dhet ∨ x.entry.source = .sha ∨
       x.entry.source = .cha ∨ x.entry.source = .sa) ∧ (op = .luk ∨ op = .retain)) ↔ _
    cases x.entry <;> simp [Entry.source,h]
  cases s with
  | luk =>
    rw [offer,Bool.or_eq_true,base,choice _ (.inl rfl)]
    cases x.entry <;> simp [Permit]
  | audible =>
    rw [offer,Bool.or_eq_true,choice _ (.inr rfl),Bool.not_eq_true',← Bool.not_eq_true,base]
    cases x.entry <;> simp [Permit]

structure Boundary where
  entry : Entry
  hasA : Bool
  sign : B063.Sic
  deriving DecidableEq

def branches (x : Input) :=
  if available x then
    ([B063.Sic.luk,.audible].filter (offer x)).map fun s =>
      (s,Boundary.mk x.entry (augmented x) s)
  else []

def Reached (x : Input) (s : B063.Sic) (b : Boundary) :=
  Domain x ∧ Permit x.entry s ∧ b.entry = x.entry ∧ b.sign = s ∧
    (b.hasA = true ↔ ¬ Linked x)

private theorem frame (x : Input) (s : B063.Sic) (b : Boundary) :
    Reached x s b ↔ Domain x ∧ Permit x.entry s ∧ b = ⟨x.entry,augmented x,s⟩ := by
  rcases b with ⟨r,a,t⟩
  rw [Reached,← augmented_iff]
  cases a <;> cases augmented x <;> simp [and_assoc]

-- connects: Panini.Certified.PastStems | Panini.Certified.RootChanges | branches_iff | Only the produced sic goes to compulsory and elective loss tests, preserving both choices when dheṭ is in their overlap.
theorem branches_iff (x : Input) (s : B063.Sic) (b : Boundary) :
    (s,b) ∈ branches x ↔ Reached x s b := by
  rw [frame]
  have mem : s ∈ [B063.Sic.luk,.audible] := by cases s <;> simp
  by_cases h : Domain x
  · simp only [branches,available_iff,h,if_true,List.mem_map,List.mem_filter,
      offer_iff,Prod.mk.injEq,true_and]
    constructor
    · rintro ⟨_,⟨_,p⟩,rfl,rfl⟩
      exact ⟨p,rfl⟩
    · rintro ⟨p,rfl⟩
      exact ⟨s,⟨mem,p⟩,rfl,rfl⟩
  · simp [branches,available_iff,h]

def opening : Pass Input B063.Sic Boundary where
  accepts := Domain
  allows := Reached
  run := branches
  checked := branches_iff
  progress x := by
    constructor
    · intro h
      by_cases k : x.entry = .guard
      · exact ⟨.audible,_,(frame ..).mpr ⟨h,.inl k,rfl⟩⟩
      · exact ⟨.luk,_,(frame ..).mpr ⟨h,k,rfl⟩⟩
    · rintro ⟨_,_,h⟩
      exact h.1

/-! ## Carry the history through the personal substitution

At this test the audible branch still has its s, before iṭ. The lost
branch exposes the last vowel of the verbal stem. Only the latter is
tested for ā by the restriction. -/

def initial (a : Bool) : List Char := if a then ['a'] else []

def personal (b : Boundary) (e : B063.Ending) : Absolutives.Personal :=
  let text := initial b.hasA ++ b.entry.text ++ (if b.sign == .audible then ['s'] else [])
  {mode := .lung,current := some (.original B063.jhi),left := [.sic b.sign],text := text,
   result := (text,e)}

def grant (b : Boundary) :=
  let p := personal b .jus
  Absolutives.generalJus p && (b.sign == .audible || Absolutives.restricted p)

def ending (b : Boundary) : B063.Ending :=
  if grant b then .jus else .original B063.jhi

theorem grant_iff (b : Boundary) :
    grant b = true ↔ b.sign = .audible ∨ b.entry ≠ .be := by
  have general : Absolutives.generalJus (personal b .jus) = true :=
    (Absolutives.exactGeneralJus.iff_spec _).mpr
      ⟨⟨.inr (.inr (.inl rfl)),.inl ⟨b.sign,[],rfl⟩⟩,rfl,rfl,rfl⟩
  simp only [grant,Bool.and_eq_true,general,true_and,Bool.or_eq_true,beq_iff_eq]
  rcases b with ⟨r,a,s⟩
  cases s with
  | audible => simp
  | luk =>
    have aa : Absolutives.EndsA (personal ⟨r,a,.luk⟩ .jus) ↔ r ≠ .be := by
      rw [← Absolutives.ends_iff]
      cases r <;> cases a <;> decide
    simp only [reduceCtorEq,false_or,Absolutives.exactRestriction.iff_spec]
    constructor
    · rintro ⟨_,_,h|h⟩
      · exact aa.mp h.1
      · have impossible : B063.Ending.jus = .original B063.jhi := h.2.2.2
        contradiction
    · intro h
      exact ⟨rfl,⟨[],rfl⟩,.inl ⟨aa.mpr h,rfl,rfl,rfl⟩⟩

def Personal (r : Entry) (s : B063.Sic) (e : B063.Ending) :=
  ((s = .audible ∨ r ≠ .be) ∧ e = .jus) ∨
  (s = .luk ∧ r = .be ∧ e = .original B063.jhi)

theorem ending_iff (b : Boundary) (e : B063.Ending) :
    e = ending b ↔ Personal b.entry b.sign e := by
  cases h : b.sign <;> by_cases k : b.entry = .be <;> simp [ending,grant_iff,Personal,h,k]

/-! ## Augment both sides of an audible boundary

The second pass is intentionally unavailable for an audible bhū.
Its coverage is proved from the first pass, including every optional
alternative. -/

def base (b : Boundary) := initial b.hasA ++ b.entry.slp

def paired (b : Boundary) : AugmentChoices.Double :=
  ⟨{root := String.mk b.entry.slp,anga := base b,affix := .sic,pada := .para,
    onset := 's',out := ['i','s']},base b ++ ['s']⟩

def ready (b : Boundary) :=
  b.sign == .luk || AugmentChoices.sakRun (paired b)

def Qualified (b : Boundary) := b.sign = .luk ∨ b.entry ≠ .be

theorem ready_iff (b : Boundary) : ready b = true ↔ Qualified b := by
  have sak : AugmentChoices.sakRun (paired b) = true ↔ b.entry ≠ .be := by
    rw [AugmentChoices.exactSak.iff_spec]
    have site : AugmentChoices.Site (paired b).suffix :=
      ⟨rfl,rfl,by change AugmentChoices.Val 's'; unfold AugmentChoices.Val; decide⟩
    rw [AugmentChoices.Sak]
    change (AugmentChoices.Site (paired b).suffix ∧ AugmentChoices.Affix.sic = .sic ∧
      AugmentChoices.Pada.para = .para ∧
      (String.mk b.entry.slp = "yam" ∨ String.mk b.entry.slp = "ram" ∨
        String.mk b.entry.slp = "nam" ∨ (∃ t, base b = t ++ ['A'])) ∧
      base b ++ ['s'] = base b ++ ['s'] ∧ ['i','s'] = ['i','s']) ↔ _
    simp only [site,true_and,and_true,← List.getLast?_eq_some_iff]
    rcases b with ⟨r,a,s⟩
    dsimp only [base]
    cases r <;> cases a <;> decide
  rw [ready,Bool.or_eq_true,beq_iff_eq,sak]
  rfl

structure Result where
  stem : List Char
  formative : List Char
  personal : B063.Ending
  deriving DecidableEq

def finish (b : Boundary) : Result :=
  match b.sign with
  | .luk => ⟨base b,[],ending b⟩
  | .audible => ⟨(paired b).leftOut,(paired b).suffix.out,ending b⟩

def segment : B063.Sic → List Char
  | .luk => []
  | .audible => ['i','s']

def Outcome (r : Entry) (a : Bool) (s : B063.Sic) (o : Result) :=
  o.stem = (initial a ++ r.slp) ++ (if s = .luk then [] else ['s']) ∧
  o.formative = segment s ∧ Personal r s o.personal

theorem finish_iff (b : Boundary) (o : Result) :
    o = finish b ↔ Outcome b.entry b.hasA b.sign o := by
  rcases o with ⟨l,f,e⟩
  rw [Outcome,← ending_iff]
  cases h : b.sign <;> simp [finish,h,base,paired,segment]

def closing : Pass Boundary B063.Ending Result where
  accepts := Qualified
  allows b e o := Qualified b ∧ e = o.personal ∧ Outcome b.entry b.hasA b.sign o
  run b := if ready b then [((finish b).personal,finish b)] else []
  checked b e o := by
    rw [← finish_iff]
    by_cases h : Qualified b
    · simp only [ready_iff,h,if_true,List.mem_singleton,Prod.mk.injEq,true_and]
      constructor <;> rintro ⟨eq,rfl⟩ <;> exact ⟨eq,rfl⟩
    · simp [ready_iff,h]
  progress b := by
    constructor
    · intro h
      exact ⟨_,finish b,h,rfl,(finish_iff ..).mp rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

theorem safe : opening.Feeds closing := by
  intro x s b h
  change Qualified b
  obtain ⟨_,p,rfl⟩ := (frame x s b).mp h
  cases s with
  | luk => exact .inl rfl
  | audible =>
    refine .inr ?_
    change x.entry ≠ .be
    intro k
    rw [k] at p
    simp [Permit] at p

def grammar := opening.chain closing safe
def run (x : Input) := grammar.outputs x

/-- Only the date and word links, count, lexical contrasts and the
observed segments and marked ending enter this criterion. No trial
or choice of a rule number is required. -/
def Reading (x : Input) (o : Result) :=
  Domain x ∧ ∃ a s, (a = true ↔ ¬ Linked x) ∧ Permit x.entry s ∧ Outcome x.entry a s o

-- connects: Panini.Certified.RootChanges | Panini.Certified.Absolutives | run_iff | The history of the actual active sign selects the scope of the jus restriction, exposing bhū only on the lost branch.
-- connects: Panini.Certified.RootChanges | Panini.Certified.AugmentChoices | run_iff | Elective retention and the homonym outside the loss rule expose both the sak and iṭ sites, while luk removes both.
theorem run_iff (x : Input) (o : Result) : o ∈ run x ↔ Reading x o := by
  rw [run,Pass.realizes]
  change (∃ p : B063.Sic × Boundary × B063.Ending,
    Reached x p.1 p.2.1 ∧ Qualified p.2.1 ∧ p.2.2 = o.personal ∧
      Outcome p.2.1.entry p.2.1.hasA p.2.1.sign o) ↔ _
  constructor
  · rintro ⟨⟨s,b,e⟩,h,_,_,k⟩
    obtain ⟨d,p,rfl⟩ := (frame x s b).mp h
    exact ⟨d,augmented x,s,augmented_iff x,p,k⟩
  · rintro ⟨d,a,s,ha,p,k⟩
    have h : Reached x s ⟨x.entry,a,s⟩ := ⟨d,p,rfl,rfl,ha⟩
    exact ⟨⟨s,⟨x.entry,a,s⟩,o.personal⟩,h,safe x s _ h,rfl,k⟩

theorem progress (x : Input) : Domain x ↔ ∃ o, o ∈ run x := by
  simp only [run,Pass.realizes]
  exact (grammar.progress x).trans exists_comm

theorem continues {x : Input} {s : B063.Sic} {b : Boundary}
    (h : (s,b) ∈ branches x) :
    ∃ e o, ((s,b,e),o) ∈ grammar.run x :=
  opening.continues closing safe h

/-- Even with the hidden history removed the sign can be recovered
from the observable formative, including on an optional branch. -/
theorem recover (x : Input) (s : B063.Sic) :
    (∃ o, o ∈ run x ∧ o.formative = segment s) ↔ Domain x ∧ Permit x.entry s := by
  constructor
  · rintro ⟨o,h,k⟩
    obtain ⟨d,_,t,_,p,_,u,_⟩ := (run_iff ..).mp h
    have eq : t = s := by
      have a := u.symm.trans k
      cases t <;> cases s <;> first | rfl | contradiction
    exact ⟨d,eq ▸ p⟩
  · rintro ⟨d,p⟩
    let b : Boundary := ⟨x.entry,augmented x,s⟩
    have f := (finish_iff b (finish b)).mp rfl
    exact ⟨finish b,(run_iff ..).mpr ⟨d,_,s,augmented_iff x,p,f⟩,f.2.1⟩

theorem two_signs (x : Input) :
    ((∃ o, o ∈ run x ∧ o.formative = []) ∧ (∃ o, o ∈ run x ∧ o.formative = ['i','s'])) ↔
      Domain x ∧ (x.entry = .smell ∨ x.entry = .dhet) := by
  change ((∃ o, o ∈ run x ∧ o.formative = segment .luk) ∧
    (∃ o, o ∈ run x ∧ o.formative = segment .audible)) ↔ _
  rw [recover x .luk,recover x .audible]
  cases x.entry <;> simp [Permit]

/-- The preceding words and dates are scanned by total list functions.
The opening filters two histories. Each goes through a fixed acyclic
sequence with at most one continuation. No search fuel is used. -/
theorem bound (x : Input) : (run x).length ≤ 2 := by
  have short (bs : List Boundary) : (bs.flatMap closing.outputs).length ≤ bs.length := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      have one : (closing.outputs b).length ≤ 1 := by
        simp only [Pass.outputs,List.length_map,closing]
        split <;> simp
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  rw [run,grammar,Pass.outputs_chain]
  refine Nat.le_trans (short _) ?_
  simp only [Pass.outputs,List.length_map,opening,branches]
  split
  · rw [List.length_map]
    exact List.length_filter_le _ _
  · decide

/-! ## Witnesses and matched controls -/
private def today (r : Entry) : Input :=
  {entry := r,count := 5,time := ⟨40,30,0,⟨33,some 2⟩,[]⟩}

example : run (today .place) = [⟨"aDA".toList,[],.jus⟩] ∧
    run (today .dhet) =
      [⟨"aDA".toList,[],.jus⟩,⟨"aDAs".toList,['i','s'],.jus⟩] := by decide

example : run (today .drink) = [⟨"apA".toList,[],.jus⟩] ∧
    run (today .guard) = [⟨"apAs".toList,['i','s'],.jus⟩] ∧
    ⟨"apA".toList,[],.jus⟩ ∉ run (today .guard) ∧
    ⟨"apA".toList,['i','s'],.jus⟩ ∉ run (today .guard) := by decide

example : run (today .stand) = [⟨"asTA".toList,[],.jus⟩] ∧
    run (today .be) = [⟨"aBU".toList,[],.original B063.jhi⟩] ∧
    ⟨"aBU".toList,[],.jus⟩ ∉ run (today .be) := by decide

private def earlier := {today .smell with time := ⟨40,30,0,⟨22,some 2⟩,[]⟩}

example : run earlier = [] ∧ run {earlier with words := [.mang 1]} = [] ∧
    run {earlier with words := [.mang 0,.other]} =
      [⟨"GrA".toList,[],.jus⟩,⟨"GrAs".toList,['i','s'],.jus⟩] ∧
    run {today .smell with count := 2} = [] ∧
    run {today .smell with current := some .cli} = [] := by decide

end Panini.Whole.SignLoss
