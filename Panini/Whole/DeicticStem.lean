import Panini.Whole.Attachment
import Panini.Whole.TimeWord
import Panini.Certified.PronounScope
import Panini.Certified.Declension
import Panini.Certified.VerbAlternation
import Panini.Certified.VowelStrength

/-!
# Two oblique rows of the masculine demonstratives, relative and interrogative

Ordinary cardinal reference, genitive or locative, singular or dual. The
lexeme is a bare prātipadika in its principal use. There is no akac, no
anvādeśa substitution, no compound, accent, verse or external sandhi.
A rejected reading is outside this model. It need not be ungrammatical.

We compute the current short-a stem before looking for a substitute
for ṅas or ṅi. At idam it is the onset of that *substitute* (or of
surviving dual os) that decides between deleting id and replacing it
with an. Only after that choice do we consume the remaining stem vowel
and the dual ending. The trace keeps the original index even where
two dual spellings coincide. Forms are given at pause.

Kāśikā at 7.2.102–103 on principal use and scope, 7.1.12 and 15 on
short-a endings, 7.2.112–113 on id, and Nyāsa at 7.2.112 on anayoḥ.
The implementation orders independent prefix and final-vowel changes
for this interface. It makes no claim to prescribe a global schedule.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.102.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.103.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.112.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.104.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
-/

namespace Panini.Whole.DeicticStem
open Panini.Batch Panini.Certified

inductive Base where
  | tad | etad | yad | idam | kim
  deriving DecidableEq

def key : Base → String
  | .tad => "tad"
  | .etad => "etad"
  | .yad => "yad"
  | .idam => "idam"
  | .kim => "kim"

inductive Row where
  | gen | loc
  deriving DecidableEq

inductive Column where
  | one | two
  deriving DecidableEq

def row : Row → B063.Case
  | .gen => .gen
  | .loc => .loc

def col : Column → B063.Count
  | .one => .sg
  | .two => .du

structure Input where
  lex : Base
  use : PronounChanges.Use
  cas : Row
  count : Nat

def Domain (x : Input) :=
  x.use = .principal ∧ (x.count = 1 ∨ x.count = 2)

def Numbered (k : Nat) : Column → Prop
  | .one => k = 1
  | .two => k = 2

def choose (r : Row) (k : Nat) : Option Column :=
  if Nominal.acceptsNumber (row r) k .sg then some .one
  else if Nominal.acceptsNumber (row r) k .du then some .two else none

theorem choose_iff (r : Row) (k : Nat) (m : Column) :
    choose r k = some m ↔ Numbered k m := by
  cases m <;> by_cases h : k = 1 <;>
    simp [choose,Nominal.number_iff,Nominal.Numbered,Numbered,h]

def citation (r : Row) (n : Column) :=
  Nominal.notationOf (Nominal.recorded (row r) (col n))

def nominal (x : Input) (n : Column) :=
  Feminines.inflect ⟨.stem,key x.lex,row x.cas,col n,key x.lex,citation x.cas n⟩

theorem nominal_ok (x : Input) (n : Column) : nominal x n = true := by
  simp [nominal,citation,(Nominal.recitations (row x.cas) (col n)).2.1,
    Feminines.exactSup.iff_spec,Feminines.isInflection,Feminines.Nominal]

def carrier (x : Input) : PronounScope.Carrier :=
  ⟨[key x.lex],match x.use with
    | .principal => .direct
    | .name => .name
    | .subordinate => .subordinate⟩

theorem designated (x : Input) :
    PronounScope.byGana (carrier x) = true ↔ x.use = .principal := by
  have k : key x.lex ∈ PronounScope.sarvadi := by cases x.lex <;> decide
  rw [PronounScope.exactSarvadi.iff_spec,PronounScope.memberEnd]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases u : x.use <;> simp_all [carrier]
  · exact ⟨by simp [carrier,h],by simp [carrier,h],key x.lex,k,[],rfl⟩

/-! The original marked citation supplies the grammatical index. At
the first stem test only the current onset is needed (a, i or o). -/
def right (r : Row) (n : Column) : PronounChanges.Boundary :=
  { kind := .sup (row r) (col n)
    sounds := [match r,n with
      | _,.two => .o
      | .gen,.one => .a
      | .loc,.one => .i] }

def trial (x : Input) (n : Column) (w : List Char) : PronounChanges.MemberQuery :=
  let a := (key x.lex).toList
  ⟨[],⟨key x.lex,x.use,a.dropLast,a.getLast?.getD ' '⟩,right x.cas n,w⟩

def propose (x : Input) (n : Column) : Option String :=
  let a := (key x.lex).toList.dropLast ++ ['a']
  if PronounChanges.generalA (trial x n a) then some (TimeWord.merge a)
  else if PronounChanges.kimRule "ka" (trial x n "ka".toList) then some "ka"
  else none

/-- The lexical part left of the short a after collapse. -/
def initial : Base → List Char
  | .tad => ['t']
  | .etad => ['e','t']
  | .yad => ['y']
  | .idam => ['i','d']
  | .kim => ['k']

def shortBase (b : Base) := initial b ++ ['a']

-- connects: Panini.Certified.PronounChanges | Panini.Whole.TimeWord | selection | A genuine sup supplies the vibhakti and neither of the two exceptional kim environments. Contract the two adjacent short vowels after the final-segment change only.
theorem selection (x : Input) (n : Column) :
    propose x n = if x.use = .principal then some (String.mk (shortBase x.lex)) else none := by
  have v : PronounChanges.Vibhakti (right x.cas n).kind :=
    Or.inl ⟨_,_,rfl⟩
  have t : ¬ PronounChanges.StartsTH (right x.cas n) := by
    cases x.cas <;> cases n <;> simp [right,PronounChanges.StartsTH]
  have a : (right x.cas n).kind ≠ .atAffix := by simp [right]
  have series : PronounChanges.InSeries (key x.lex) ↔ x.lex ≠ .kim := by
    cases x.lex <;> simp [key,PronounChanges.InSeries]
  have interrogative : key x.lex = "kim" ↔ x.lex = .kim := by
    cases x.lex <;> decide
  simp only [propose,PronounChanges.exactGeneralA.iff_spec,PronounChanges.generalASpec,
    PronounChanges.exactKa.iff_spec,PronounChanges.kaSpec,PronounChanges.Kim,
    PronounChanges.Result,trial,v,t,a,series,interrogative,List.nil_append,
    true_and,and_true,not_false_eq_true]
  by_cases h : x.use = .principal
  · by_cases e : x.lex = .kim
    · simp [e,h]
      exact ⟨a,rfl⟩
    · have eq : (key x.lex).data.dropLast = initial x.lex ++ ['a'] := by
        cases u : x.lex <;> first | rfl | exact (e u).elim
      simp [e,h,eq,List.append_assoc,TimeWord.merged,shortBase]
  · simp [h]

/-! Inspect both oblique prescriptions on the actual stem. Proposals
are read out of the local generators. No table of surface case forms
is consulted by the program. -/
open Declension.ShortA (Query choices)

def request (b : Base) (r : Row) (n : Column) (s : List Char) (e : B160.Ending) :
    Query :=
  ⟨s,some (key b).data,if r = .gen then .gen else .loc,
    if n = .one then .sg else .du,e⟩

def offers (b : Base) (r : Row) (n : Column) (s : List Char) :=
  let q := request b r n s .luk
  choices q .triple ++ choices q .specialPair

theorem offered (b : Base) (r : Row) (n : Column) (s : List Char) (e : B160.Ending) :
    e ∈ offers b r n s ↔
      (∃ p, s = p ++ ['a']) ∧ n = .one ∧
      ((r = .gen ∧ e = .replace "sya") ∨ (r = .loc ∧ e = .replace "smin")) := by
  let q := request b r n s e
  rw [offers,List.mem_append]
  change (e ∈ choices q .triple ∨ e ∈ choices q .specialPair) ↔ _
  have a := Declension.orderedObliques.iff_spec q
  have d := Declension.specialPair.iff_spec q
  simp only [Declension.ShortA.run,decide_eq_true_eq] at a d
  rw [show e ∈ choices q .triple ↔ _ from a,show e ∈ choices q .specialPair ↔ _ from d]
  cases r <;> cases n <;>
    simp [Declension.ShortA.triple,Declension.ShortA.special,Declension.ShortA.short,
      Declension.ShortA.pronoun,q,request]

def substitute (b : Base) (r : Row) (n : Column) (s : List Char) (raw : String) :
    Option String :=
  match (offers b r n s).head? with
  | some (.replace a) => some a
  | none => if n = .two then some raw else none
  | _ => none

def exponent : Row → Column → String
  | .gen,.one => "sya"
  | .loc,.one => "smin"
  | _,.two => "os"

private theorem firstOf {α : Type} (l : List α) (a : α)
    (h : ∀ e, e ∈ l ↔ e = a) : l.head? = some a := by
  cases l with
  | nil => exact (List.not_mem_nil ((h a).mpr rfl)).elim
  | cons x xs => exact congrArg some ((h x).mp (by simp))

-- connects: Panini.Certified.PronounChanges | Panini.Certified.Declension | selectedEnding | The contracted short-a output licenses sya or smin in the singular. Neither applies to either os cell.
theorem selectedEnding (x : Input) (n : Column) (h : x.use = .principal) :
    ((propose x n).bind fun s => substitute x.lex x.cas n s.toList (citation x.cas n)) =
      some (exponent x.cas n) := by
  rw [selection,if_pos h]
  change substitute x.lex x.cas n (shortBase x.lex) _ = _
  have sh : ∃ p, shortBase x.lex = p ++ ['a'] := ⟨_,rfl⟩
  cases n with
  | one =>
    have hd : (offers x.lex x.cas .one (shortBase x.lex)).head? =
        some (.replace (exponent x.cas .one)) := by
      apply firstOf
      intro e
      rw [offered]
      cases x.cas <;> simp [sh,exponent]
    simp [substitute,hd]
  | two =>
    have no : offers x.lex x.cas .two (shortBase x.lex) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e
      simp [offered]
    simp only [substitute,no,List.head?_nil]
    cases x.cas <;> rfl

/-! Test the actual initial of the effective ending, not the initial
assumed by the earlier batch paradigm. For the SLP1 test we supply
just the first segment, a single s or o in both transcriptions. -/

def slot (r : Row) (n : Column) : B170.Slot :=
  ⟨if r = .gen then .gen else .loc,if n = .one then .sg else .du⟩

def changeId (r : Row) (n : Column) (s : List Char) (e : String) : Option (List Char) :=
  let c := e.toList.head?.getD ' '
  let u := B170.idamNonSu (slot r n).ap c s
  let q : VerbAlternation.Proximal :=
    { key := "idam", inf := .sup (slot r n), word := s,
      out := u, ending := e.toList.take 1 }
  if (if B170.vocalic c then VerbAlternation.anRun q else VerbAlternation.lossRun q)
    then some u else none

def late (b : Base) (r : Row) (n : Column) (s : List Char) (e : String) :=
  if b = .idam then changeId r n s e else some s

def body (b : Base) (n : Column) : List Char :=
  match b,n with
  | .idam,.one => []
  | .idam,.two => ['a','n']
  | _,_ => initial b

theorem id_change (r : Row) (n : Column) :
    changeId r n (shortBase .idam) (exponent r n) =
      some (body .idam n ++ ['a']) := by
  have ap : VerbAlternation.Ap (.sup (slot r n)) :=
    (VerbAlternation.ap_iff _).mp (by cases r <;> cases n <;> rfl)
  have hs : 's' ∈ B175.consonants := by decide
  have ho : 'o' ∈ B175.vowels := by decide
  have live : (slot r n).ap = true := by cases r <;> cases n <;> rfl
  cases n with
  | one =>
    have single : (exponent r .one).toList.take 1 = ['s'] := by cases r <;> rfl
    have hd : (exponent r .one).toList.head?.getD ' ' = 's' := by cases r <;> rfl
    simp only [changeId,hd,live,single]
    change (if VerbAlternation.lossRun
      { key := "idam", inf := .sup (slot r .one), word := ['i','d','a'],
        out := ['a'], ending := ['s'] } then
          some ['a'] else none) = some ['a']
    simp [VerbAlternation.exactLoss.iff_spec,VerbAlternation.Loss,
      VerbAlternation.ObliqueSite,ap,hs]
  | two =>
    have double : exponent r .two = "os" := by cases r <;> rfl
    simp only [changeId,double,live]
    change (if VerbAlternation.anRun
      { key := "idam", inf := .sup (slot r .two), word := ['i','d','a'],
        out := ['a','n','a'], ending := ['o'] } then
          some ['a','n','a'] else none) = some ['a','n','a']
    simp [VerbAlternation.exactAn.iff_spec,VerbAlternation.AnStem,
      VerbAlternation.ObliqueSite,VerbAlternation.Changes,ap,ho]

theorem late_ok (b : Base) (r : Row) (n : Column) :
    late b r n (shortBase b) (exponent r n) = some (body b n ++ ['a']) := by
  cases b <;> first | exact id_change r n | rfl

/-! At os there are two successive contacts. The spelling of the
first edit is passed to the test for the second. -/
def raiseOs (n : Column) (s : List Char) (e : String) : Option (List Char) :=
  let q : VowelStrength.Query :=
    { last := if s.getLast? = some 'a' then .a else .other
      ending := if n = .two ∧ e = "os" then .du .os else .other
      proposed := VowelStrength.change .e
      right := [.o,.s], sarvanaman := true }
  if VowelStrength.dualE q then some (s.dropLast ++ ['e']) else none

def window : Sandhi.Window :=
  ⟨Sandhi.basic .e,Sandhi.basic .o,true,
    [Sandhi.basic .a,Sandhi.basic .y,Sandhi.basic .o]⟩

def contact (s : List Char) (e : String) : Option String :=
  match s.reverse,e.toList with
  | 'e' :: t,['o','s'] =>
    if Sandhi.beforeVowel Sandhi.ec window then
      Conflict.Transfer.Trace.finish (t.reverse ++ ['a','y','o'])
    else none
  | _,_ => none

def finish (n : Column) (s : List Char) (e : String) : Option String :=
  match n with
  | .one => some (String.mk (s ++ e.toList))
  | .two => (raiseOs n s e).bind fun v => contact v e

def tail : Row → Column → List Char
  | .gen,.one => ['a','s','y','a']
  | .loc,.one => ['a','s','m','i','n']
  | _,.two => ['a','y','o','ḥ']

-- connects: Panini.Certified.VowelStrength | Panini.Certified.Sandhi | finish_ok | The e replacing a in front of dual os is the input to the ay expansion, leaving os to supply o and the final s for ru and visarga.
theorem finish_ok (p : List Char) (r : Row) (n : Column) :
    finish n (p ++ ['a']) (exponent r n) = some (String.mk (p ++ tail r n)) := by
  cases n with
  | one =>
    cases r <;> simp only [finish,exponent,List.append_assoc] <;> rfl
  | two =>
    have up : raiseOs .two (p ++ ['a']) "os" = some (p ++ ['e']) := by
      simp [raiseOs,VowelStrength.exactDual.iff_spec,VowelStrength.dualSpec,
        VowelStrength.change]
    have ec : Sandhi.beforeVowel Sandhi.ec window = true :=
      (Sandhi.exactExpansion.iff_spec _).mpr
        ⟨rfl,Or.inr (Or.inl (by decide)),.e,[Sandhi.basic .a,Sandhi.basic .y],
          rfl,by decide,rfl⟩
    rw [show exponent r .two = "os" by cases r <;> rfl,
      show tail r .two = ['a','y','o','ḥ'] by cases r <;> rfl]
    change (raiseOs .two (p ++ ['a']) "os").bind (fun s => contact s "os") =
      some (String.mk (p ++ ['a','y','o','ḥ']))
    rw [up,Option.some_bind]
    simp [contact,show "os".toList = ['o','s'] by rfl,ec,
      Conflict.Transfer.Trace.final_s,List.append_assoc]

structure Trace where
  index : Fin 21
  middle : List Char
  ending : String
  stem : List Char
  deriving DecidableEq

def inflect (x : Input) (n : Column) : Option (Trace × String) := do
  guard (nominal x n && PronounScope.byGana (carrier x))
  let a ← propose x n
  let e ← substitute x.lex x.cas n a.toList (citation x.cas n)
  let s ← late x.lex x.cas n a.toList e
  let w ← finish n s e
  return (⟨Nominal.cellIndex (row x.cas) (col n),a.toList,e,s⟩,w)

def run (x : Input) : List (Trace × String) :=
  ((choose x.cas x.count).bind (inflect x)).toList

/-! The specification gives the address in the triplet array,
the two stem shapes, the intervening suffix and the whole word
directly from lexical identity, row and column. -/
def address : Row → Column → Fin 21
  | .gen,.one => 15
  | .gen,.two => 16
  | .loc,.one => 18
  | .loc,.two => 19

def record (b : Base) (r : Row) (n : Column) : Trace :=
  ⟨address r n,shortBase b,exponent r n,body b n ++ ['a']⟩

def word (b : Base) (r : Row) (n : Column) : String :=
  String.mk (body b n ++ tail r n)

def Derives (x : Input) (h : Trace) (w : String) :=
  ∃ n, Numbered x.count n ∧ x.use = .principal ∧
    h = record x.lex x.cas n ∧ w = word x.lex x.cas n

theorem inflect_eq (x : Input) (n : Column) :
    inflect x n = if x.use = .principal then
      some (record x.lex x.cas n,word x.lex x.cas n) else none := by
  have index : Nominal.cellIndex (row x.cas) (col n) = address x.cas n := by
    cases x.cas <;> cases n <;> rfl
  by_cases h : x.use = .principal
  · have e := selectedEnding x n h
    rw [selection,if_pos h,Option.some_bind] at e
    simp only [inflect,guard,Bool.and_eq_true,nominal_ok,designated,h,true_and,if_true,
      Option.bind_eq_bind,Option.some_bind,selection,e]
    change ((late x.lex x.cas n (shortBase x.lex) (exponent x.cas n)).bind _) = _
    rw [late_ok,Option.some_bind,finish_ok]
    simp [record,word,index]
  · simp [inflect,guard,nominal_ok,designated,h]

-- connects: Panini.Certified.Declension | Panini.Certified.VerbAlternation | complete | Compute the effective pronominal suffix before selecting loss or an for idam. The counted cell determines the full auditable history and word at pause.
-- connects: Panini.Whole.Attachment | Panini.Certified.PronounChanges | complete | Check the original address, number, principal role and actual stem substitution on one shared nominal input.
theorem complete (x : Input) (h : Trace) (w : String) :
    (h,w) ∈ run x ↔ Derives x h w := by
  simp only [run,Option.mem_toList,Option.mem_def,Option.bind_eq_some,choose_iff,inflect_eq]
  by_cases u : x.use = .principal <;> simp [u,Derives,eq_comm]

theorem progress (x : Input) :
    Domain x ↔ ∃ h w, (h,w) ∈ run x := by
  simp only [complete,Derives]
  constructor
  · rintro ⟨p,a|a⟩
    · exact ⟨_,_,.one,a,p,rfl,rfl⟩
    · exact ⟨_,_,.two,a,p,rfl,rfl⟩
  · rintro ⟨_,_,n,a,p,_⟩
    exact ⟨p,by cases n <;> simp_all [Numbered]⟩

def grammar : Pass Input Trace String where
  accepts := Domain
  allows := Derives
  run := run
  checked := complete
  progress x := by simpa only [complete] using progress x

/-- All stages are acyclic and all list operations structural.
There is at most one completed path, even before erasing the trace. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  unfold run
  cases (choose x.cas x.count).bind (inflect x) <;> simp

theorem words (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔
      x.use = .principal ∧ ∃ n, Numbered x.count n ∧ w = word x.lex x.cas n := by
  rw [Pass.realizes]
  change (∃ h, Derives x h w) ↔ _
  exact ⟨fun ⟨_,n,k,p,_,e⟩ => ⟨p,n,k,e⟩,fun ⟨p,n,k,e⟩ => ⟨_,n,k,p,rfl,e⟩⟩

-- connects: Panini.Certified.Declension | Panini.Batch.B170 | supplied_onset | Discharge the batch paradigm's assumed initial from the actual affix, and recover its entire masculine idam stem at the pre-grade site.
theorem supplied_onset (u : PronounChanges.Use) (r : Row) (k : Nat)
    (h : Trace) (w : String) (ok : (h,w) ∈ run ⟨.idam,u,r,k⟩) :
    ∃ n, Numbered k n ∧ h.ending.toList.head? = some (slot r n).initial ∧
      h.stem = B170.idamMasc (slot r n) := by
  obtain ⟨n,a,_,t,_⟩ := (complete _ _ _).mp ok
  refine ⟨n,a,?_⟩
  rw [t]
  cases r <;> cases n <;> exact ⟨rfl,rfl⟩

/-- The dual alone has a common surface form across these two
rows. The two successful traces retain distinct grammatical slots. -/
theorem common (b : Base) (u : PronounChanges.Use) (k : Nat) :
    (∃ h j w, (h,w) ∈ run ⟨b,u,.gen,k⟩ ∧ (j,w) ∈ run ⟨b,u,.loc,k⟩ ∧
      h.index ≠ j.index) ↔ u = .principal ∧ k = 2 := by
  simp only [complete,Derives]
  constructor
  · rintro ⟨h,j,w,⟨m,a,p,_,s⟩,⟨n,d,_,_,l⟩,_⟩
    have eq := s.symm.trans l
    refine ⟨p,?_⟩
    cases m <;> cases n <;> simp only [Numbered] at a d
    · have eq' := congrArg String.data eq
      simp [word,tail] at eq'
    all_goals assumption
  · rintro ⟨p,d⟩
    exact ⟨_,_,_,⟨.two,d,p,rfl,rfl⟩,⟨.two,d,p,rfl,rfl⟩,by
      change (16 : Fin 21) ≠ 19
      decide⟩

theorem controls :
    grammar.outputs ⟨.idam,.principal,.gen,1⟩ = ["asya"] ∧
    grammar.outputs ⟨.idam,.principal,.loc,1⟩ = ["asmin"] ∧
    grammar.outputs ⟨.idam,.principal,.loc,2⟩ = ["anayoḥ"] ∧
    grammar.outputs ⟨.etad,.principal,.gen,2⟩ = ["etayoḥ"] ∧
    grammar.outputs ⟨.kim,.principal,.loc,1⟩ = ["kasmin"] ∧
    grammar.outputs ⟨.yad,.principal,.gen,1⟩ = ["yasya"] ∧
    grammar.outputs ⟨.tad,.principal,.loc,2⟩ = ["tayoḥ"] ∧
    grammar.outputs ⟨.idam,.name,.loc,2⟩ = [] ∧
    grammar.outputs ⟨.kim,.subordinate,.loc,1⟩ = [] ∧
    grammar.outputs ⟨.idam,.principal,.loc,3⟩ = [] ∧
    grammar.outputs ⟨.etad,.principal,.gen,0⟩ = [] := by decide +kernel

theorem stale :
    changeId .loc .one "ida".toList "i" = some "ana".toList ∧
    changeId .loc .one "ida".toList "smin" = some "a".toList ∧
    (⟨18,"ida".toList,"smin","ana".toList⟩,"asmin") ∉
      run ⟨.idam,.principal,.loc,1⟩ ∧
    (record .idam .gen .two,"anayoḥ") ∉ run ⟨.idam,.principal,.loc,2⟩ := by
  decide +kernel

end Panini.Whole.DeicticStem
