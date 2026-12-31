import Panini.Whole.KeptCase
import Panini.Certified.Sandhi

/-!
# A name for a due, from the two subantas to the vowel junction

The Kāśikā under saṃjñāyām (heading 2.1.44, site navigation 2.1.43)
makes the name a property of the whole and excludes separation. The
Nyāsa under 6.3.10 explicitly cites this formation. At 6.3.9–10 the
short-a locative is normally retained. We follow the Bālamanoramā's
three separate implications at 6.3.10. Each pair requires the remaining
condition. The Nyāsa defines kāra by the king's share for protection.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.43.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.10.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.87.htm

Input supplies the earlier case analysis, the intended conventional
pair of occurrences in a register of names, semantic units, region,
and classification of the payment. The basis of assessment is an
ordinary masculine or neuter short-a stem, singular. The head is an
analysed nominative singular, supplied in IAST at its first character.
Only consonant or short u onsets with ordinary contact are in scope.
Only established pairs count as actual names. The model neither
discovers local usage nor infers the original assessment relation.

The result is an unaccented compound stem after this junction, before
tripādī (including any later deletion of y) and outer inflection.
Assume no special replacements or other retention grounds. This
extends KeptCase's interface past the two separate pieces. Its bandha,
the payee and supervisor accent cases, and dative terms are excluded.
-/

namespace Panini.Whole.DueCase

open Batch Certified
open Nominal (Affixed Tail BaseOf)

structure Input where
  left : Nominal.Request
  initial : Char
  rest : String
  basis : Nat
  payment : Nat
  leftUnit : Nat
  rightUnit : Nat
  names : List (Nat × Nat)
  region : Nat
  eastern : List Nat
  crownShare : Bool
  protection : Bool

def head (x : Input) := String.mk (x.initial :: x.rest.data)
def Named (x : Input) := (x.basis,x.payment) ∈ x.names
def East (x : Input) := x.region ∈ x.eastern
def Tax (x : Input) := x.crownShare = true ∧ x.protection = true
def Consonant (x : Input) := x.initial ∈ CaseRetention.consonants

def pair (x : Input) (a : Affixed) (r : CaseCompounds.Result) : CaseCompounds.Query :=
  {left := {key := x.left.stem,unitId := x.leftUnit,vibhakti := KeptCase.convert a.cas,
            object := x.basis,ground := 0}
   right := {key := head x,unitId := x.rightUnit,vibhakti := .nom,
             object := x.payment,ground := 1}
   context := {readings := if x.names.contains (x.basis,x.payment) then [.name] else []}
   result := r}

def form (x : Input) (a : Affixed) (r : CaseCompounds.Result) :=
  CaseCompounds.run .locative CaseCompounds.naming (pair x a r)

theorem form_iff (x : Input) (a : Affixed) (r : CaseCompounds.Result) :
    form x a r = true ↔ x.leftUnit = x.rightUnit ∧ Named x ∧
      a.cas = .loc ∧ r = .tatpurusa .left .right := by
  have l : KeptCase.convert a.cas = .loc ↔ a.cas = .loc := by cases a.cas <;> decide
  have n : CaseCompounds.Reading.name ∈ (pair x a r).context.readings ↔ Named x := by
    by_cases h : (x.basis,x.payment) ∈ x.names <;> simp [pair,Named,h]
  rw [form,CaseCompounds.exactLocativeName.iff_spec]
  constructor
  · rintro ⟨i,j,ne,u,c,m,w⟩
    have nm := n.mp m
    have v := w.resolve_right (fun z => z.2 m)
    cases i <;> cases j <;>
      simp [pair,CaseCompounds.Query.get,CaseCompounds.InFrame,l] at ne u c
    exact ⟨u,nm,c,v⟩
  · rintro ⟨u,m,c,v⟩
    exact ⟨.left,.right,by decide,u,l.mpr c,n.mpr m,.inl v⟩

def start (x : Input) : Option Affixed :=
  (Nominal.produce x.left).bind fun p =>
    if (x.initial == 'u' || CaseRetention.consonants.contains x.initial) &&
        p.2.num == .sg && form x p.2 (.tatpurusa .left .right)
    then some p.2 else none

def Ready (x : Input) (b : String) :=
  BaseOf x.left.stem b ∧ (x.initial = 'u' ∨ Consonant x) ∧
  x.left.count = 1 ∧ x.leftUnit = x.rightUnit ∧ Named x ∧ x.left.cas = .loc

def Domain (x : Input) := ∃ b, Ready x b
def cell (x : Input) (b : String) : Affixed :=
  ⟨b,x.left.gender,.loc,.sg,B063.sup .loc .sg⟩

-- connects: Panini.Whole.Attachment | Panini.Certified.CaseCompounds | start_iff | The numbered dependent picked by the paradigm must head the subordinate slot of this specific obligatory name.
theorem start_iff (x : Input) (a : Affixed) :
    start x = some a ↔ ∃ b, Ready x b ∧ a = cell x b := by
  simp only [start,Nominal.selected,Option.bind_eq_some,Option.map_eq_some']
  constructor
  · rintro ⟨p,⟨b,hb,n,hn,rfl⟩,m⟩
    split at m
    · rename_i e
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,
        form_iff,Nominal.attachAt] at e
      obtain ⟨⟨o,rfl⟩,u,f,l,_⟩ := e
      cases m
      exact ⟨b,⟨(Nominal.parse_iff ..).mp hb,o,(Nominal.column ..).mp hn,u,f,l⟩,
        by simp [Nominal.attachAt,cell,l]⟩
    · contradiction
  · rintro ⟨b,⟨hb,o,hn,u,f,l⟩,rfl⟩
    refine ⟨_,⟨b,(Nominal.parse_iff ..).mpr hb,.sg,(Nominal.column ..).mpr hn,rfl⟩,?_⟩
    unfold Consonant at o
    simp [form_iff,Nominal.attachAt,cell,o,u,f,l]

/-! The name is formed. Compare the ordinary aluk and the restricted
luk proposal on precisely the same internal occurrence. -/

def frame (x : Input) : CaseRetention.Frame :=
  {left := {key := x.left.stem},right := {key := head x},
   usage := .due (x.eastern.contains x.region) (x.crownShare && x.protection)}

def query (x : Input) (a : Affixed) (z : Option String) : CaseRetention.Query :=
  ⟨frame x,a.cas,a.num,z⟩

def grant (x : Input) (a : Affixed) :=
  Retention.heading 9 && CaseRetention.locative (fun f => f.usage.isName)
    .preserve (query x a (some a.suffix))

def veto (x : Input) (a : Affixed) :=
  Retention.heading 10 && CaseRetention.due (query x a none)

def Preserve (x : Input) :=
  (East x → Consonant x → Tax x) ∧
  (Tax x → Consonant x → East x) ∧
  (East x → Tax x → Consonant x)

theorem atName {x : Input} {b : String} (h : Ready x b) (z : Option String) :
    CaseRetention.Locative (query x (cell x b) z) ∧ CaseRetention.Named (frame x).usage :=
  ⟨⟨⟨rfl,_,rfl⟩,'a',⟨b.data,h.1.1⟩,.inl rfl⟩,by simp [CaseRetention.Named,frame]⟩

theorem granted {x : Input} {b : String} (h : Ready x b) :
    grant x (cell x b) = true := by
  rw [grant,Bool.and_eq_true,Retention.scope,CaseRetention.exactDesignation.iff_spec]
  exact ⟨by decide,(atName h _).1,(atName h (some "ṅi")).2,_,rfl,(B063.readSupIff ..).mpr rfl⟩

theorem onset (x : Input) : CaseRetention.Begins (frame x).right ↔ Consonant x := by
  simp [CaseRetention.Begins,frame,head,Consonant]

theorem veto_iff {x : Input} {b : String} (h : Ready x b) :
    veto x (cell x b) = true ↔ ¬ Preserve x := by
  have t : CaseRetention.Tax (frame x) ↔ Tax x := by
    simp [CaseRetention.Tax,frame,Tax]
  have e : CaseRetention.east (frame x) = true ↔ East x := by
    simp [CaseRetention.east,frame,East]
  have d : CaseRetention.east (frame x) = false ↔ ¬ East x := by
    rw [← Bool.not_eq_true,e]
  have n : ¬CaseRetention.Retained (query x (cell x b) none) := by
    simp [CaseRetention.Retained,query]
  obtain ⟨l,m⟩ := atName h none
  have named : CaseRetention.Named (query x (cell x b) none).f.usage := m
  have empty : CaseRetention.Deleted (query x (cell x b) none) := rfl
  simp only [veto,Bool.and_eq_true,Retention.scope,CaseRetention.exactDues.iff_spec,
    CaseRetention.Dues,l,named,n,empty,and_false,false_or,and_true,true_and]
  simp only [query,t,e,d,onset,Preserve]
  by_cases a : East x <;> by_cases c : Consonant x <;> by_cases k : Tax x <;>
    simp [a,c,k]

-- connects: Panini.Whole.Retention | Panini.Certified.CaseRetention | priority | A narrower removal defeats the general name grant precisely when one of the three pairwise restrictions fails.
theorem priority {x : Input} {b : String} (h : Ready x b) :
    (grant x (cell x b) && !veto x (cell x b)) = true ↔ Preserve x := by
  simp only [granted h,Bool.true_and,Bool.not_eq_true',← Bool.not_eq_true,veto_iff h]
  exact ⟨fun n => Classical.byContradiction n,fun p n => n p⟩

/-! The actual output tail, rather than any regional or tax feature,
chooses between a + u and e + u. -/

inductive Edit where | plain | merge | expand
  deriving DecidableEq

abbrev Trace := Option String × Edit

def lastVowel (s : String) : Sandhi.Letter :=
  if s == "a" then Sandhi.basic .a else if s == "e" then Sandhi.basic .e else .accessory

def fuse (s : String) :=
  Sandhi.basicGuna ⟨lastVowel s,Sandhi.basic .u,true,[Sandhi.basic .o]⟩
def expand (s : String) :=
  Sandhi.beforeVowel Sandhi.ec
    ⟨lastVowel s,Sandhi.basic .u,true,[Sandhi.basic .a,Sandhi.basic .y,Sandhi.basic .u]⟩

theorem contacts (s : String) (h : s = "a" ∨ s = "e") :
    (fuse s = true ↔ s = "a") ∧ (expand s = true ↔ s = "e") := by
  rw [fuse,expand,Sandhi.exactGuna.iff_spec,Sandhi.exactExpansion.iff_spec]
  have vowel : Sandhi.Ac (Sandhi.basic .u) := .inl (by decide)
  rcases h with rfl|rfl <;>
    simp [Sandhi.Guna,Sandhi.A,Sandhi.Graded,Sandhi.gunaRows,Sandhi.BeforeVowel,
      Sandhi.MapsTo,Sandhi.ecRows,lastVowel,Sandhi.Letter.base,
      Sandhi.basic,B126.Phone.radical]
  exact vowel

def join (x : Input) (t : Tail) : Option (Edit × String) :=
  if x.initial == 'u' then
    if fuse t.text then some (.merge,t.base ++ "o" ++ x.rest)
    else if expand t.text then some (.expand,t.base ++ "ayu" ++ x.rest)
    else none
  else some (.plain,t.base ++ t.text ++ head x)

def Spelling (x : Input) (b s : String) (c : Edit) (w : String) :=
  (Consonant x ∧ c = .plain ∧ w = b ++ s ++ head x) ∨
  (x.initial = 'u' ∧ s = "a" ∧ c = .merge ∧ w = b ++ "o" ++ x.rest) ∨
  (x.initial = 'u' ∧ s = "e" ∧ c = .expand ∧ w = b ++ "ayu" ++ x.rest)

theorem distinct (x : Input) (u : x.initial = 'u') : ¬Consonant x := by
  rw [Consonant,u]
  decide

theorem join_iff {x : Input} {b : String} (h : Ready x b) {s : String}
    (v : s = "a" ∨ s = "e") (c : Edit) (w : String) :
    join x ⟨b,s⟩ = some (c,w) ↔ Spelling x b s c w := by
  obtain ⟨a,e⟩ := contacts s v
  by_cases u : x.initial = 'u'
  · have k := distinct x u
    rcases v with rfl|rfl <;> simp [join,Spelling,u,k,a,e,eq_comm]
  · have k := h.2.1.resolve_left u
    simp [join,Spelling,u,k]
    exact and_congr eq_comm eq_comm

def emit (x : Input) (z : Option String) (t : Tail) : List (Trace × String) :=
  (join x t).toList.map fun (c,w) => ((z,c),w)

def finish (x : Input) (a : Affixed) : List (Trace × String) :=
  if KeptCase.deletion a.num .pratipadika then
    if grant x a && !veto x a then
      (Nominal.compute false a).flatMap fun p => emit x (some a.suffix) p.2
    else emit x none ⟨a.base,"a"⟩
  else []

def run (x : Input) : List (Trace × String) :=
  match start x with
  | none => []
  | some a => finish x a

def Reading (x : Input) (t : Trace) (w : String) :=
  ∃ b, Ready x b ∧
    ((Preserve x ∧ (∃ z, t.1 = some z ∧ (B063.Case.loc,B063.Count.sg) ∈ B063.readSup z) ∧
       Spelling x b "e" t.2 w) ∨
     (¬Preserve x ∧ t.1 = none ∧ Spelling x b "a" t.2 w))

theorem emit_iff {x : Input} {b : String} (h : Ready x b) {s : String}
    (v : s = "a" ∨ s = "e") (z : Option String) (t : Trace) (w : String) :
    (t,w) ∈ emit x z ⟨b,s⟩ ↔ t.1 = z ∧ Spelling x b s t.2 w := by
  obtain ⟨p,c⟩ := t
  simp [emit,Option.mem_def,join_iff h v,eq_comm]
  exact and_comm

-- connects: Panini.Whole.KeptCase | Panini.Whole.Resolution | finish_eq | Both internal slots admit luk. Only a protected first slot runs through nominal resolution, supplying e instead of the bare a at the junction.
theorem finish_eq (x : Input) (b : String) :
    finish x (cell x b) =
      if grant x (cell x b) && !veto x (cell x b) then
        emit x (some "ṅi") ⟨b,"e"⟩ else emit x none ⟨b,"a"⟩ := by
  have d := (KeptCase.deletion_iff (cell x b).num .pratipadika).mpr (.inr rfl)
  rw [finish,if_pos d,Nominal.computed]
  simp [cell,Nominal.underlying,B063.sup]

theorem finish_iff {x : Input} {b : String} (h : Ready x b) (t : Trace) (w : String) :
    (t,w) ∈ finish x (cell x b) ↔
      (Preserve x ∧ (∃ z, t.1 = some z ∧ (B063.Case.loc,B063.Count.sg) ∈ B063.readSup z) ∧
        Spelling x b "e" t.2 w) ∨
      (¬Preserve x ∧ t.1 = none ∧ Spelling x b "a" t.2 w) := by
  rw [finish_eq]
  split
  · rename_i k
    simp [emit_iff h (Or.inr rfl : "e" = "a" ∨ "e" = "e"),(priority h).mp k,
      B063.readSupIff,B063.sup]
  · rename_i k
    simp [emit_iff h (Or.inl rfl : "a" = "a" ∨ "a" = "e"),mt (priority h).mpr k]

-- connects: Panini.Certified.CaseRetention | Panini.Certified.Sandhi | run_iff | Given two analysed members the effective case choice determines the legal joint replacement and the whole resulting stem.
theorem run_iff (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Reading x t w := by
  constructor
  · unfold run
    cases e : start x with
    | none => simp
    | some a =>
      obtain ⟨b,h,rfl⟩ := (start_iff ..).mp e
      exact fun m => ⟨b,h,(finish_iff h ..).mp m⟩
  · rintro ⟨b,h,m⟩
    rw [run,(start_iff x (cell x b)).mpr ⟨b,h,rfl⟩]
    exact (finish_iff h ..).mpr m

theorem exists_spelling {x : Input} {b : String} (h : Ready x b) {s : String}
    (v : s = "a" ∨ s = "e") : ∃ c w, Spelling x b s c w := by
  rcases h.2.1 with u|k
  · rcases v with rfl|rfl
    · exact ⟨.merge,_,.inr (.inl ⟨u,rfl,rfl,rfl⟩)⟩
    · exact ⟨.expand,_,.inr (.inr ⟨u,rfl,rfl,rfl⟩)⟩
  · exact ⟨.plain,_,.inl ⟨k,rfl,rfl⟩⟩

theorem progress (x : Input) : Domain x ↔ ∃ t w, (t,w) ∈ run x := by
  simp only [run_iff]
  constructor
  · rintro ⟨b,h⟩
    by_cases k : Preserve x
    · obtain ⟨c,w,m⟩ := exists_spelling h (Or.inr rfl : "e" = "a" ∨ "e" = "e")
      exact ⟨(some "ṅi",c),w,b,h,.inl ⟨k,⟨_,rfl,(B063.readSupIff ..).mpr rfl⟩,m⟩⟩
    · obtain ⟨c,w,m⟩ := exists_spelling h (Or.inl rfl : "a" = "a" ∨ "a" = "e")
      exact ⟨(none,c),w,b,h,.inr ⟨k,rfl,m⟩⟩
  · rintro ⟨_,_,b,h,_⟩
    exact ⟨b,h⟩

def grammar : Pass Input Trace String where
  accepts := Domain
  allows := Reading
  run := run
  checked := run_iff
  progress x := by simpa only [run_iff] using progress x

/-- The lexical scans are finite. There is at most one attachment,
one resolution of the internal ending and one contact, with no retry. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  have one (z : Option String) (t : Tail) : (emit x z t).length ≤ 1 := by
    unfold emit
    cases join x t <;> simp
  unfold run
  cases e : start x with
  | none => simp
  | some a =>
    obtain ⟨b,_,rfl⟩ := (start_iff ..).mp e
    change (finish x (cell x b)).length ≤ 1
    rw [finish_eq]
    split <;> apply one

/-- The guṇa trace recovers both the geography and the interpretation
as a protection tax, without inspecting the register of payments. -/
theorem merge_iff (x : Input) :
    (∃ z w, ((z,.merge),w) ∈ run x) ↔
      Domain x ∧ x.initial = 'u' ∧ East x ∧ Tax x := by
  simp only [run_iff,Reading,Spelling]
  constructor
  · rintro ⟨z,w,b,h,k⟩
    simp at k
    obtain ⟨g,_,u,_⟩ := k
    have c := distinct x u
    by_cases e : East x <;> by_cases t : Tax x <;> simp [Preserve,e,t,c] at g
    exact ⟨⟨b,h⟩,u,e,t⟩
  · rintro ⟨⟨b,h⟩,u,e,t⟩
    have g : ¬Preserve x := fun p => distinct x u (p.2.2 e t)
    exact ⟨none,_,b,h,.inr ⟨g,rfl,.inr (.inl ⟨u,trivial,trivial,rfl⟩)⟩⟩

/-! Stems of the four Kāśikā examples at 6.3.10. The context values
instantiate its three explicit contrasts. Geographic indices are local.
The non-tax example asserts only absence of a royal protection levy. -/

def plough : Input :=
  {left := ⟨"hala",.neuter,.loc,1⟩,initial := 'd',rest := "vipadikā",
   basis := 3,payment := 4,leftUnit := 9,rightUnit := 9,names := [(3,4)],
   region := 1,eastern := [1],crownShare := true,protection := true}
def otherDue : Input :=
  {plough with
   left := ⟨"abhyarhita",.neuter,.loc,1⟩,initial := 'p',rest := "aśu"
   crownShare := false,protection := false}
def herd : Input :=
  {plough with left := ⟨"yūtha",.neuter,.loc,1⟩,initial := 'p',rest := "aśu",region := 2}
def flock : Input :=
  {plough with left := ⟨"avikaṭa",.masc,.loc,1⟩,initial := 'u',rest := "raṇa"}

theorem attested :
    run plough = [((some "ṅi",.plain),"haledvipadikā")] ∧
    run otherDue = [((none,.plain),"abhyarhitapaśu")] ∧
    run herd = [((none,.plain),"yūthapaśu")] ∧
    run flock = [((none,.merge),"avikaṭoraṇa")] := by decide +kernel

/-- Controlled predictions under changed circumstances, with the same
name registration. The expansion is the pre-tripādī result only. -/
theorem contrasts :
    run {plough with region := 2} = [((none,.plain),"haladvipadikā")] ∧
    run {flock with region := 2} = [((some "ṅi",.expand),"avikaṭayuraṇa")] ∧
    run {flock with protection := false} = [((some "ṅi",.expand),"avikaṭayuraṇa")] := by
  decide +kernel

theorem controls :
    run {plough with names := [(4,3)]} = [] ∧
    run {plough with rightUnit := 8} = [] ∧
    run {plough with left := {plough.left with cas := .gen}} = [] ∧
    run {plough with left := {plough.left with count := 2}} = [] ∧
    run {plough with left := {plough.left with stem := "nadī"}} = [] ∧
    form plough (cell plough "hal") .separate = false ∧
    "avikaṭayuraṇa" ∉ grammar.outputs flock := by decide +kernel

end Panini.Whole.DueCase
