import Panini.Whole.NityaFinite
import Panini.Whole.Agreement
import Panini.Whole.Pass
import Panini.Derivation.VerbalStem
import Panini.Certified.RootGrades
import Panini.Certified.VerbAlternation
import Panini.Certified.Sandhi

/-!
# From the sense of sṛ to the contact of its substitute with śap

One unprefixed bhvādi entry in a supplied sense. The upstream analysis
fixes the ordinary parasmaipada reading, including disambiguation of pā
'drink', excludes competing class signs and supplies the rapid-motion
distinction for sṛ. We check time, role, vacancy of the stem-sign slot,
person and number. Only agent laṭ with a positive controller count is
in scope. In particular we exclude transferred object status.

The two sṛ requests have the same root, possible guṇa and inflection.
Kāśikā and Nyāsa on 7.3.78 restrict the substitution to rapid motion.
We test it before committing to the regular proposal. Its output is
*dhau*, still awaiting 6.1.78. For the a-final substitutions we take
the final a as real at this step, following the second explanation
for piba in the Kāśikā. We retain the right vowel at the internal
contact. The analysis of that a is a convention for the other cited
a-final forms. We take guṇa for tṝ in the environment of tarati,
without trying to settle the general competition with 7.1.100.

The endpoint is the thematic word in all nine active slots as in
VerbalStem, before final s changes, accent or external junctions.
There is no inference of valency, class, voice or lexical sense from
spelling, and no coverage of the remaining roots or signs is implied.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.97.htm
* https://ashtadhyayi.com/dhatu/01.1124
* https://sanskritvidya.com/dhatu/sr
-/

namespace Panini.Whole.PresentGrade

open Batch Certified Derivation Grammar
open Sandhi (basic)

inductive Reading where
  | move (rapid : Bool)
  | cross | drink | see | stand
  deriving DecidableEq

def Reading.key : Reading → RootGrades.Thematic
  | .move _ => .srGo
  | .cross => .other
  | .drink => .paDrink
  | .see => .drsh
  | .stand => .stha

def Reading.fast : Reading → Bool
  | .move b => b
  | _ => false

def Reading.root (r : Reading) : String :=
  if r = .cross then "tṝ" else r.key.key

/-- SLP1 split at the final sound for the independent general proposal. -/
def Reading.split : Reading → List Char × Char
  | .move _ => (['s'],'f')
  | .cross => (['t'],'F')
  | .drink => (['p'],'A')
  | .see => (['d','f'],'S')
  | .stand => (['s','T'],'A')

structure Request where
  reading : Reading
  time : Tense.Calendar
  party : Personal.Party
  associate : Option B018.Associate := none
  meaning : PastStems.Use := .agent
  current : Option PastStems.Marker := none

def Frame (q : Request) :=
  Tense.Present q.time ∧ q.meaning = .agent ∧ q.current = none

def Domain (q : Request) := Frame q ∧ 0 < q.party.count

def Chosen (q : Request) (a : Personal.Agreement) :=
  Agreement.CertifiedChoice q.party q.associate .parasmai
    (Agreement.make .parasmai a.person a.number)

theorem chosen_iff (q : Request) (a : Personal.Agreement) :
    Chosen q a ↔ Personal.controller q.party q.associate = some a := by
  rw [Chosen,Agreement.controls]
  exact and_iff_left rfl

def slot (a : Personal.Agreement) : B063.Slot :=
  {pada := .parasmai
   person := match a.person with
     | .prathama => .third | .madhyama => .second | .uttama => .first
   count := match a.number with
     | .eka => .sg | .dvi => .du | .bahu => .pl}

def personal (a : Personal.Agreement) : Absolutives.Designation :=
  {basis := .dhatoh, personal := some (.lat,slot a), markers := [], out := [.sarvadhatuka]}

def requestSign (q : Request) (a : Personal.Agreement) : PastStems.Input :=
  {root := .lex q.reading.root, meaning := q.meaning, current := q.current,
   next := .other (Agreement.make .parasmai a.person a.number).citation,
   sarva := Absolutives.assigns (personal a) .sarvadhatuka}

def offer (q : Request) (a : Personal.Agreement) :=
  PastStems.trial (requestSign q a) .sap

def admitted (q : Request) (a : Personal.Agreement) :=
  Tense.ongoing {time := q.time,result := .give .lat} &&
  q.meaning != .objectAgent && PastStems.run PastStems.sap (offer q a)

-- connects: Panini.Certified.Absolutives | Panini.Certified.PastStems | admitted_iff | The selected personal slot supplies the sārvadhātuka classification for the vacant agent slot.
theorem admitted_iff (q : Request) (a : Personal.Agreement) :
    admitted q a = true ↔ Frame q := by
  have sv : Absolutives.assigns (personal a) .sarvadhatuka = true :=
    (Absolutives.exactSarva.iff_spec _).mpr ⟨rfl,.inl ⟨_,_,rfl⟩,rfl⟩
  have given : PastStems.Gives (offer q a) .sap :=
    (PastStems.shape_iff _ _ _ _ _).mp rfl
  simp only [admitted,Bool.and_eq_true,Tense.exactPresent.iff_spec,Tense.OngoingLaw,
    PastStems.exactSap.iff_spec,PastStems.Sap,given,and_true]
  simp only [PastStems.Stem,
    PastStems.Vacant,PastStems.Agent,offer,PastStems.trial,requestSign,sv,Frame]
  cases q.meaning <;> simp

/-- The marker log is read at the slot actually granted. No other slot
in this interface has a śap log. The audible and deleted channels feed
different decisions. -/
def parseSign : PastStems.Marker → Markers.Log
  | .sap => Nitya.theme
  | _ => []

def body (l : Markers.Log) := Markers.spell (Markers.audible l)

def initial (l : Markers.Log) : RootGrades.Marker :=
  .other (if l.head? == some (.lasaku .sh) then some 'S' else none)

def designation (l : Markers.Log) : Absolutives.Designation :=
  {basis := .dhatoh, personal := none,
   markers := (Markers.spell (Markers.deleted l)).toList, out := [.sarvadhatuka]}

def sign (l : Markers.Log) : VerbAlternation.Suffix :=
  {cls := if Absolutives.assigns (designation l) .sarvadhatuka then .sarva else .other,
   text := (body l).toList,
   marks := if (designation l).markers.contains 'p' then [.p] else [.ng]}

theorem retained :
    Nitya.Theme ∧ body Nitya.theme = "a" ∧
    RootGrades.ShMarked (initial Nitya.theme) ∧
    Absolutives.SarvaSpec (designation Nitya.theme) ∧
    VerbAlternation.Free (sign Nitya.theme) := by
  exact ⟨Nitya.theme_ok,Nitya.theme_ok.2.2.2.2,.inr rfl,
    (Absolutives.exactSarva.iff_spec _).mp rfl,(VerbAlternation.free_iff _).mp rfl⟩

def trial (r : Reading) (l : Markers.Log) (w : String) : RootGrades.Theme :=
  ⟨r.key,initial l,r.fast,w⟩

def Special (r : Reading) (l : Markers.Log) (w : String) :=
  RootGrades.ThemeChange (trial r l w)

def lookup (r : Reading) :=
  B174.substitutions[B174.themeRoots.idxOf r.key.key]?

def special (r : Reading) (l : Markers.Log) :=
  (lookup r).filter fun w => RootGrades.themeRun (trial r l w)

theorem special_iff (r : Reading) (l : Markers.Log) (w : String) :
    special r l = some w ↔ Special r l w := by
  rw [Special,← RootGrades.exactThemes.iff_spec]
  have atIndex : RootGrades.themeRun (trial r l w) = true → lookup r = some w := by
    intro h
    simp only [RootGrades.themeRun,Bool.and_eq_true,beq_iff_eq] at h
    exact h.2
  cases hk : lookup r with
  | none =>
    have no := mt atIndex (show lookup r ≠ some w by simp [hk])
    simp [special,hk,no]
  | some u =>
    by_cases e : u = w
    · subst u
      simp [special,hk,Option.filter]
    · have no := mt atIndex (show lookup r ≠ some w by simp [hk,e])
      simp [special,hk,Option.filter,e,no]

def site (r : Reading) (l : Markers.Log) (w : String) : VerbAlternation.Site :=
  ⟨r.split.1,r.split.2,[],sign l,w.toList,false,false⟩

def Ordinary (r : Reading) (l : Markers.Log) (w : String) :=
  VerbAlternation.Regular (site r l w)

/-- The only successful regular outputs here use the same ASCII
characters in SLP1 and IAST. There is no generic script conversion. -/
def proposed (r : Reading) := String.mk (r.split.1 ++ B175.guna r.split.2)

def ordinary (r : Reading) (l : Markers.Log) :=
  if VerbAlternation.regularRun (site r l (proposed r)) then some (proposed r) else none

theorem ordinary_iff (r : Reading) (l : Markers.Log) (w : String) :
    ordinary r l = some w ↔ Ordinary r l w := by
  rw [Ordinary,← VerbAlternation.exactRegular.iff_spec]
  have unique : VerbAlternation.regularRun (site r l w) = true → w = proposed r := by
    intro h
    simp only [VerbAlternation.regularRun,VerbAlternation.applyGrade,Bool.and_eq_true,
      beq_iff_eq] at h
    have e := h.2.2
    cases w
    simpa [site,proposed] using e
  unfold ordinary
  split
  · rename_i h
    exact ⟨fun g => Option.some.inj g ▸ h, fun g => congrArg some (unique g).symm⟩
  · rename_i h
    exact iff_of_false (by simp) (fun g => h (unique g ▸ g))

def Resolved (r : Reading) (l : Markers.Log) (w : String) :=
  Special r l w ∨ ((¬ ∃ u, Special r l u) ∧ Ordinary r l w)

def resolve (r : Reading) (l : Markers.Log) :=
  match special r l with
  | some w => some w
  | none => ordinary r l

-- connects: Panini.Certified.RootGrades | Panini.Certified.VerbAlternation | resolve_iff | An available cited substitution displaces the otherwise live final-ik proposal for the same root and formative.
theorem resolve_iff (r : Reading) (l : Markers.Log) (w : String) :
    resolve r l = some w ↔ Resolved r l w := by
  cases h : special r l <;>
    simp [resolve,Resolved,← special_iff,h,ordinary_iff]

/-- The citation or graded string before it encounters the audible a. -/
def raw : Reading → String
  | .move true => "dhau"
  | .move false => "sar"
  | .cross => "tar"
  | .drink => "piba"
  | .see => "paśya"
  | .stand => "tiṣṭha"

theorem selected (r : Reading) : resolve r Nitya.theme = some (raw r) := by
  cases r with
  | move b => cases b <;> rfl
  | _ => rfl

theorem raw_iff (r : Reading) (w : String) :
    Resolved r Nitya.theme w ↔ w = raw r := by
  rw [← resolve_iff,selected,Option.some.injEq,eq_comm]

theorem priority (b : Bool) :
    Ordinary (.move b) Nitya.theme "sar" ∧
    (Resolved (.move b) Nitya.theme "sar" ↔ b = false) ∧
    (Resolved (.move b) Nitya.theme "dhau" ↔ b = true) := by
  rw [← ordinary_iff,raw_iff,raw_iff]
  cases b <;> decide

structure Seed where
  a : Personal.Agreement
  left : String
  right : String
  deriving DecidableEq

def plant (q : Request) (a : Personal.Agreement) : Option Seed :=
  if admitted q a then
    let l := parseSign (offer q a).out.slot
    (resolve q.reading l).map fun w => ⟨a,w,body l⟩
  else none

def prepare (q : Request) :=
  (Personal.controller q.party q.associate).bind (plant q)

def Prepared (q : Request) (s : Seed) :=
  Frame q ∧ Chosen q s.a ∧ Resolved q.reading Nitya.theme s.left ∧ s.right = "a"

-- connects: Panini.Certified.PastStems | Panini.Certified.RootGrades | prepare_iff | Read the actual śap slot to recover the initial it for lexical substitution and send the separate audible vowel forward.
theorem prepare_iff (q : Request) (s : Seed) :
    prepare q = some s ↔ Prepared q s := by
  have parsed (a) : parseSign (offer q a).out.slot = Nitya.theme := rfl
  obtain ⟨a,w,t⟩ := s
  simp only [prepare,Option.bind_eq_some,plant,parsed,selected,retained.2.1,
    Prepared,raw_iff,chosen_iff]
  by_cases h : Frame q
  · simp [fun b => (admitted_iff q b).mpr h,h,eq_comm]
    exact ⟨fun ⟨_,k,rfl,g⟩ => ⟨k,g⟩, fun ⟨k,g⟩ => ⟨_,k,rfl,g⟩⟩
  · simp [fun b => mt (admitted_iff q b).mp h,h]

def first : Pass Request Unit Seed where
  accepts := Domain
  allows q _ s := Prepared q s
  run q := (prepare q).toList.map fun s => ((),s)
  checked := by
    rintro q ⟨⟩ s
    simp [prepare_iff]
  progress := by
    intro q
    constructor
    · rintro ⟨frame,pos⟩
      cases c : Personal.controller q.party q.associate with
      | none => exact False.elim ((Nat.ne_of_gt pos) ((Personal.controller_missing ..).mp c))
      | some a =>
        exact ⟨(),⟨a,raw q.reading,"a"⟩,frame,(chosen_iff ..).mpr c,(raw_iff ..).mpr rfl,rfl⟩
    · rintro ⟨_,s,f,c,_⟩
      refine ⟨f,Nat.pos_of_ne_zero fun z => ?_⟩
      have h := (Personal.controller_missing q.party q.associate).mpr z
      rw [(chosen_iff ..).mp c] at h
      contradiction

/-! The next pass sees only the two strings and the agreement.
It cannot query the lexical entry, its sense or the chosen grade. -/

def edge (w : String) : Option (String × Sound) :=
  match w.toList.reverse with
  | 'a' :: xs => some (String.mk xs.reverse,.a)
  | 'u' :: 'a' :: xs => some (String.mk xs.reverse,.au)
  | 'r' :: xs => some (String.mk xs.reverse,.r)
  | _ => none

def expands (sym : Sound) :=
  Sandhi.beforeVowel Sandhi.ec ⟨basic sym,basic .a,true,[Sandhi.aa,basic .v,basic .a]⟩

def coalesces (sym : Sound) :=
  Sandhi.internal {w := ⟨basic sym,basic .a,true,[basic .a]⟩}

theorem expands_iff (sym : Sound) : expands sym = true ↔ sym = .au := by
  rw [expands,Sandhi.exactExpansion.iff_spec]
  constructor
  · rintro ⟨_,_,x,z,k,h,e⟩
    change some sym = some x at k
    obtain rfl := Option.some.inj k
    simp only [Sandhi.ecRows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨g,rfl⟩
    · simp [Sandhi.aa,basic] at e
    · simp [Sandhi.aa,basic] at e
    · simp [Sandhi.aa,basic] at e
    · exact g
  · rintro rfl
    exact (Sandhi.exactExpansion.iff_spec _).mp rfl

theorem coalesces_iff (sym : Sound) : coalesces sym = true ↔ sym = .a := by
  rw [coalesces,Sandhi.exactInternal.iff_spec]
  simp [Sandhi.Internal,basic]

def contact (p : String) (sym : Sound) : Option String :=
  if expands sym then some (p ++ "āv")
  else if coalesces sym then some p
  else if sym = .r then some (p ++ "r") else none

def Contact (p : String) (sym : Sound) (f : String) :=
  (sym = .a ∧ f = p) ∨ (sym = .au ∧ f = p ++ "āv") ∨ (sym = .r ∧ f = p ++ "r")

theorem contact_iff (p : String) (sym : Sound) (f : String) :
    contact p sym = some f ↔ Contact p sym f := by
  by_cases u : sym = .au
  · simp [contact,Contact,expands_iff,u,eq_comm (b := f)]
  by_cases a : sym = .a
  · simp [contact,Contact,expands_iff,coalesces_iff,a,eq_comm (b := f)]
  by_cases r : sym = .r <;>
    simp [contact,Contact,expands_iff,coalesces_iff,u,a,r,eq_comm (b := f)]

def front (s : Seed) : Option String :=
  if s.right = "a" then (edge s.left).bind fun e => contact e.1 e.2 else none

def Joined (s : Seed) (f : String) :=
  s.right = "a" ∧ ∃ p sym, edge s.left = some (p,sym) ∧ Contact p sym f

theorem front_iff (s : Seed) (f : String) : front s = some f ↔ Joined s f := by
  by_cases h : s.right = "a" <;> simp [front,h,Joined,Option.bind_eq_some,contact_iff]

def Ready (s : Seed) :=
  s.right = "a" ∧ ∃ p sym, edge s.left = some (p,sym) ∧ (sym = .a ∨ sym = .au ∨ sym = .r)

def finish (s : Seed) :=
  (front s).map fun f => (f,f ++ VerbalStem.boundary (Personal.realize .lat s.a .parasmai))

def Ended (s : Seed) (f w : String) :=
  Joined s f ∧ w = f ++ VerbalStem.expected .lat s.a .parasmai

-- connects: Panini.Certified.Sandhi | Panini.Derivation.VerbalStem | finish_iff | Pass only the front left by the internal junction to the thematic agreement boundary, realizing the shared a once.
theorem finish_iff (s : Seed) (f w : String) :
    finish s = some (f,w) ↔ Ended s f w := by
  have e := (VerbalStem.boundary_grid .lat s.a .parasmai).2.2
  simp [finish,Option.map_eq_some,front_iff,e,Ended,eq_comm (b := w)]
  exact ⟨fun ⟨_,k,rfl,g⟩ => ⟨k,g⟩, fun ⟨k,g⟩ => ⟨_,k,rfl,g⟩⟩

def last : Pass Seed String String where
  accepts := Ready
  allows := Ended
  run s := (finish s).toList
  checked := by simp [finish_iff]
  progress := by
    intro s
    constructor
    · rintro ⟨h,p,sym,g,k⟩
      have f : ∃ u, Contact p sym u := by
        rcases k with rfl|rfl|rfl
        · exact ⟨_,.inl ⟨rfl,rfl⟩⟩
        · exact ⟨_,.inr (.inl ⟨rfl,rfl⟩)⟩
        · exact ⟨_,.inr (.inr ⟨rfl,rfl⟩)⟩
      obtain ⟨u,t⟩ := f
      exact ⟨u,_,⟨h,p,sym,g,t⟩,rfl⟩
    · rintro ⟨_,_,⟨h,p,sym,g,k⟩,_⟩
      exact ⟨h,p,sym,g,k.imp And.left (fun t => t.imp And.left And.left)⟩

/-- A word-level criterion independent of the indexed substitutions,
their marker log, the intermediate citation and the sandhi tests. -/
def stem : Reading → String
  | .move true => "dhāv"
  | .move false => "sar"
  | .cross => "tar"
  | .drink => "pib"
  | .see => "paśy"
  | .stand => "tiṣṭh"

theorem joined_stem (r : Reading) (a : Personal.Agreement) :
    front ⟨a,raw r,"a"⟩ = some (stem r) := by
  cases r with
  | move b => cases b <;> rfl
  | _ => rfl

theorem survives (q : Request) (s : Seed) (h : Prepared q s) :
    front s = some (stem q.reading) := by
  obtain ⟨a,w,t⟩ := s
  obtain ⟨_,_,g,e⟩ := h
  change t = "a" at e
  have v : w = raw q.reading := (raw_iff ..).mp g
  subst w t
  exact joined_stem ..

theorem safe : first.Feeds last := by
  intro q _ s h
  apply (last.progress s).mpr
  exact ⟨_,_,(front_iff ..).mp (survives q s h),rfl⟩

def grammar := first.chain last safe
def run (q : Request) := grammar.outputs q

def Surface (q : Request) (w : String) :=
  Frame q ∧ ∃ a, Chosen q a ∧ w = stem q.reading ++ VerbalStem.expected .lat a .parasmai

theorem through (q : Request) (w : String) :
    w ∈ run q ↔ ∃ s f, Prepared q s ∧ Ended s f w := by
  rw [run,Pass.realizes]
  simp [grammar,Pass.chain,first,last]

-- connects: Panini.Certified.RootGrades | Panini.Certified.Sandhi | surface_iff | In rapid motion the substituted au opens to āv, while the a-final substitutes expose a single shared thematic vowel.
-- connects: Panini.Certified.VerbAlternation | Panini.Whole.Agreement | surface_iff | Ordinary sar and tar continue through the same nine counted controller slots as the lexical exceptions.
theorem surface_iff (q : Request) (w : String) : w ∈ run q ↔ Surface q w := by
  rw [through]
  constructor
  · rintro ⟨s,f,h,j,e⟩
    have t := (front_iff ..).mpr j
    rw [survives q s h,Option.some.injEq] at t
    exact ⟨h.1,s.a,h.2.1,t.symm ▸ e⟩
  · rintro ⟨h,a,k,e⟩
    exact ⟨⟨a,raw q.reading,"a"⟩,stem q.reading,
      ⟨h,k,(raw_iff ..).mpr rfl,rfl⟩,(front_iff ..).mp (joined_stem ..),e⟩

theorem progress (q : Request) : Domain q ↔ ∃ w, w ∈ run q := by
  simp only [run,Pass.realizes]
  rw [show Domain q = grammar.accepts q from rfl,grammar.progress]
  exact exists_comm

/-- A fixed pair of passes, each implemented with a single option.
All recursion inside them is structural on the finite source data. -/
theorem bound (q : Request) : (run q).length ≤ 1 := by
  rw [run,grammar,Pass.outputs_chain]
  simp only [Pass.outputs,first,last]
  cases prepare q with
  | none => simp
  | some s => cases e : finish s <;> simp [Pass.outputs,e]

def sample (r : Reading) (k : Nat := 1) : Request :=
  {reading := r, time := ⟨7,4,2,⟨4,some 3⟩,[]⟩, party := ⟨12,k⟩}

theorem movement :
    run (sample (.move true)) = ["dhāvati"] ∧
    run (sample (.move false)) = ["sarati"] ∧
    run (sample (.move true) 4) = ["dhāvanti"] ∧
    run (sample (.move false) 4) = ["saranti"] ∧
    run (sample .cross 2) = ["taratas"] := by decide

theorem sharedVowel :
    run (sample .drink) = ["pibati"] ∧ run (sample .see 3) = ["paśyanti"] ∧
    run {sample .stand with associate := some ⟨.asmad,12,.understood⟩} = ["tiṣṭhāmi"] ∧
    run {sample .drink with associate := some ⟨.yusmad,12,.understood⟩} = ["pibasi"] ∧
    "pibāti" ∉ run (sample .drink) ∧ "dhauati" ∉ run (sample (.move true)) := by decide

theorem rejected :
    run (sample (.move true) 0) = [] ∧
    run {sample .drink with current := some .syan} = [] ∧
    run {sample .drink with meaning := .object} = [] ∧
    run {sample .see with meaning := .objectAgent} = [] ∧
    run {sample .cross with time := ⟨8,4,2,⟨4,some 3⟩,[]⟩} = [] ∧
    special .drink (Markers.parse (.affix false false) [B008.oral .a]) = none ∧
    ordinary (.move false) (Markers.parse (.affix false false) [B008.oral .a]) = none := by
  decide

end Panini.Whole.PresentGrade
