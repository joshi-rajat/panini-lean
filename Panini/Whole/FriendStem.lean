import Panini.Whole.Attachment
import Panini.Grammar.Phonemes
import Panini.Certified.EndingChanges
import Panini.Certified.VerbAlternation
import Panini.Certified.VowelStrength
import Panini.Certified.StemLength
import Panini.Certified.LexicalChanges
import Panini.Certified.WordEndings
import Panini.Certified.Sandhi

/-!
# Why sakhāyau and sakhyau have different stems

Ordinary masculine simple sakhi and go, with case assigned and an ordinary
cardinal. Here go is the parallel o-final treatment of ṇit, not a claim about
etymology. The fragment takes nominative and accusative dual and instrumental,
dative and locative singular, all outside address. It also takes nominative
singular sakhi with or without address. Other requests are out of scope.
There is no inference of lexical status, compounds, Vedic variants, accent,
external sandhi or a general solution to rule ordering. The mapping from each
technical ending to its one remaining sound assumes ordinary it removal.

The suP is selected before testing ṇit. An ordinary su on sakhi takes anaṅ
before grading the final vowel, exposing n for 6.4.8, then 6.1.68 and 8.2.7.
Address instead has guṇa and 6.1.69. For vowel contacts we give ṇit its
effect before 6.1.77–78. The au from ṅi neither creates a new dual nor
licenses re-evaluation of the strong ending test.

* Kāśikā and Nyāsa on transferred effects, sambuddhi and the n-stem path
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.90.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.92.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.93.htm
* Standalone sakhi, its three obliques, and the ṅi substitute at 7.3.118
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.7.htm
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
* The final-vowel vṛddhi and the junctions
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
-/

namespace Panini.Whole.FriendStem

open Batch Certified
open B063 (Case Count)
open B126 (Phone Form)

inductive Lexeme where
  | friend | ox
  deriving DecidableEq, Repr

def Lexeme.front : Lexeme → Form
  | .friend => [.p .s,.p .a,.p .kh]
  | .ox => [.p .g]

def Lexeme.last : Lexeme → Phone
  | .friend => .p .i
  | .ox => .p .o

def spell (xs : Form) := Integration.Nasal.spell (xs.map Grammar.Phonemes.from126)
def slp (x : Phone) := Integration.Strong.slp (Grammar.Phonemes.from126 x)
def Lexeme.name (l : Lexeme) := spell (l.front ++ [l.last])

structure Input where
  lemma : Lexeme
  row : Case
  count : Nat
  address : Bool := false
  deriving Repr, DecidableEq

inductive Ending where
  | su | au | auT | ta | nge | ngi
  deriving DecidableEq, Repr

def Ending.slot : Ending → Case × Count
  | .su => (.nom,.sg)
  | .au => (.nom,.du)
  | .auT => (.acc,.du)
  | .ta => (.instr,.sg)
  | .nge => (.dat,.sg)
  | .ngi => (.loc,.sg)

def parse : String → Option Ending
  | "su" => some .su
  | "au" => some .au
  | "auṭ" => some .auT
  | "ṭā" => some .ta
  | "ṅe" => some .nge
  | "ṅi" => some .ngi
  | _ => none

theorem parse_iff (c : Case) (n : Count) (e : Ending) :
    parse (B063.sup c n) = some e ↔ (c,n) = e.slot := by
  cases c <;> cases n <;> cases e <;> decide

def Ending.sup : Ending → B161.Sup
  | .su => .su
  | .au => .au
  | .auT => .auT
  | .ta => .TA
  | .nge => .nge
  | .ngi => .ngi

def Ending.body : Ending → Phone
  | .su => .p .s
  | .au | .auT => .p .au
  | .ta => .aa
  | .nge => .p .e
  | .ngi => .p .i

structure Port where
  lemma : Lexeme
  address : Bool
  ending : Ending
  deriving DecidableEq, Repr

def Live (p : Port) :=
  if p.ending = .su then p.lemma = .friend else p.address = false

def live (p : Port) :=
  if p.ending == .su then p.lemma == .friend else !p.address

theorem live_iff (p : Port) : live p = true ↔ Live p := by
  by_cases h : p.ending = .su <;> simp [h,live,Live]

def here (i : Input) (e : Ending) : Port := ⟨i.lemma,i.address,e⟩

def issue (i : Input) (n : Count) : Option Ending :=
  let name := Nominal.notationOf (Nominal.recorded i.row n)
  if Nominal.acceptsNumber i.row i.count n &&
      Feminines.inflect ⟨.stem,i.lemma.name,i.row,n,i.lemma.name,name⟩
    then parse name else none

theorem issue_iff (i : Input) (n : Count) (e : Ending) :
    issue i n = some e ↔ Nominal.Numbered i.count n ∧ (i.row,n) = e.slot := by
  simp [issue,(Nominal.recitations i.row n).2.1,Nominal.number_iff,
    Feminines.exactSup.iff_spec,Feminines.isInflection,Feminines.Nominal,parse_iff]

def select (i : Input) : Option Port :=
  (Integration.NumberCase.number? i.count).bind fun n =>
    (issue i n).bind fun e =>
      if live (here i e) then some (here i e) else none

def Cell (i : Input) (e : Ending) :=
  i.row = e.slot.1 ∧ Nominal.Numbered i.count e.slot.2 ∧ Live (here i e)

def Issued (i : Input) (p : Port) := ∃ e, Cell i e ∧ p = here i e

theorem selected (i : Input) (p : Port) :
    select i = some p ↔ Issued i p := by
  simp only [select,Option.bind_eq_some,Nominal.column,issue_iff]
  constructor
  · rintro ⟨n,h,e,⟨_,k⟩,l⟩
    split at l
    · rename_i ok
      have a := congrArg Prod.fst k
      have b := congrArg Prod.snd k
      exact ⟨e,⟨a,by rw [← b]; exact h,(live_iff _).mp ok⟩,(Option.some.inj l).symm⟩
    · contradiction
  · rintro ⟨e,⟨a,b,c⟩,rfl⟩
    exact ⟨_,b,e,⟨b,by rw [a]⟩,if_pos ((live_iff _).mpr c)⟩

def Domain (i : Input) :=
  (i.lemma = .friend ∧ i.row = .nom ∧ i.count = 1) ∨
  (i.address = false ∧
    (((i.row = .nom ∨ i.row = .acc) ∧ i.count = 2) ∨
      ((i.row = .instr ∨ i.row = .dat ∨ i.row = .loc) ∧ i.count = 1)))

theorem admissible (i : Input) : Domain i ↔ ∃ p, Issued i p := by
  constructor
  · rintro (⟨h,c,n⟩ | ⟨a,⟨c|c,n⟩|⟨c|c|c,n⟩⟩)
    · exact ⟨_,.su,⟨c,n,h⟩,rfl⟩
    · exact ⟨_,.au,⟨c,n,a⟩,rfl⟩
    · exact ⟨_,.auT,⟨c,n,a⟩,rfl⟩
    · exact ⟨_,.ta,⟨c,n,a⟩,rfl⟩
    · exact ⟨_,.nge,⟨c,n,a⟩,rfl⟩
    · exact ⟨_,.ngi,⟨c,n,a⟩,rfl⟩
  · rintro ⟨_,e,⟨c,n,a⟩,_⟩
    cases e
    · exact .inl ⟨a,c,n⟩
    · exact .inr ⟨a,.inl ⟨.inl c,n⟩⟩
    · exact .inr ⟨a,.inl ⟨.inr c,n⟩⟩
    · exact .inr ⟨a,.inr ⟨.inl c,n⟩⟩
    · exact .inr ⟨a,.inr ⟨.inr (.inl c),n⟩⟩
    · exact .inr ⟨a,.inr ⟨.inr (.inr c),n⟩⟩

/-! The technical identity, surviving phone and transferred marker are
separate. The index identifies the same token throughout the transfer. -/
def Port.environment (p : Port) : EndingChanges.Environment :=
  {affix := .sup p.ending.sup, address := p.address}

def Port.head (p : Port) : EndingChanges.Head :=
  match p.lemma with
  | .friend => .sakhi
  | .ox => .other ((p.lemma.front ++ [p.lemma.last]).map slp)

def Port.index (p : Port) := Nominal.cellIndex p.ending.slot.1 p.ending.slot.2

def mark (p : Port) :=
  let x : EndingChanges.Transfer :=
    ⟨p.environment,p.head,p.index.val,(p.index.val,.operative)⟩
  EndingChanges.friendRun x || EndingChanges.oRun x

def Dual (p : Port) := p.ending = .au ∨ p.ending = .auT

def Nit (p : Port) :=
  Dual p ∨ p.ending = .su ∧ (p.lemma = .ox ∨ p.address = false)

open EndingChanges in
theorem mark_iff (p : Port) : mark p = true ↔ Nit p := by
  simp only [mark,Bool.or_eq_true,exactFriend.iff_spec,exactO.iff_spec,
    Friend,OTransfer,Marked,← List.getLast?_eq_some_iff,Strong,Call,Su,Nit,Dual]
  obtain ⟨l,a,e⟩ := p
  cases l <;> cases a <;> cases e <;> decide

def raised : Lexeme → Phone
  | .friend => .p .ai
  | .ox => .p .au

def gradeTrial (p : Port) : VerbAlternation.Site :=
  let u := p.lemma.front.map slp
  let a : VerbAlternation.Suffix :=
    {cls := .other, text := [slp p.ending.body],
     marks := (if mark p then [.nn] else []) ++
       (if p.ending == .nge || p.ending == .ngi then [.ng] else [])}
  {left := u,trial := slp p.lemma.last,right := [],a := a,
   out := u ++ [slp (raised p.lemma)]}

open VerbAlternation in
-- connects: Panini.Certified.EndingChanges | Panini.Certified.VerbAlternation | grade_iff | The effective ṇit of the selected suP licenses vṛddhi on precisely the surviving final vowel candidate.
theorem grade_iff (p : Port) :
    lastRun (gradeTrial p) = true ↔ Nit p := by
  rw [exactLast.iff_spec,Last]
  have v : RaisedSite (gradeTrial p) := by
    refine ⟨[slp (raised p.lemma)],?_,rfl⟩
    change Raised (slp p.lemma.last) _
    unfold Raised
    cases p.lemma <;> decide
  rw [and_iff_left ⟨rfl,v⟩,← mark_iff]
  simp only [Marked,gradeTrial]
  cases mark p <;> cases p.ending <;> decide

def ghi (p : Port) :=
  Bases.submit Bases.residue [.grantGhi]
    {key := p.lemma.name, next := .sup p.index, propose := .grantGhi}

theorem no_ghi (p : Port) : ghi p = false := by
  rw [← Bool.not_eq_true,ghi,Bases.exactResidue.iff_spec]
  intro h
  have k := h.1
  cases l : p.lemma with
  | friend =>
    have ex := k.2.1
    simp [l,show Lexeme.friend.name = "sakhi" from rfl] at ex
  | ox =>
    have s := k.1
    rw [← (Bases.endings _).2,l] at s
    contradiction

def classOf (p : Port) : VowelStrength.Designation := if ghi p then .ghi else .neither

def query (p : Port) (edit : VowelStrength.Edit) : VowelStrength.Query :=
  {last := if p.lemma == .friend then .i else .other,
   ending := match p.ending with
     | .su => if p.address then .sg .sambuddhi else .sg .other
     | .ngi => .sg .ngi
     | .ta => .sg .ta
     | .nge => .sg .other
     | _ => .du .other
   proposed := edit, right := [p.ending.body.radical], classOfStem := classOf p}

open VowelStrength in
-- connects: Panini.Certified.Bases | Panini.Certified.VowelStrength | locative_iff | Excluding the simple friend from ghi leaves the au-only substitution on locative ṅi.
theorem locative_iff (p : Port) :
    plainAu (query p (replace .au)) = true ↔ p.lemma = .friend ∧ p.ending = .ngi := by
  rw [exactPlainAu.iff_spec]
  simp only [plainAuSpec,query,classOf,no_ghi]
  cases p.lemma <;> cases p.ending <;> cases p.address <;>
    simp [ShortIU,Optionally,replace]

open VowelStrength in
theorem address_iff (p : Port) :
    addressGrade (query p (change .e)) = true ↔
      p.lemma = .friend ∧ p.ending = .su ∧ p.address = true := by
  rw [exactAddressGrade.iff_spec]
  simp only [addressGradeSpec,query,Graded,Grade,Optionally]
  cases p.lemma <;> cases p.ending <;> cases p.address <;> simp [change]

/-- Keep the changed stem segmented at the lengthening site. -/
def nasal (p : Port) : StemLength.Site :=
  let u := p.lemma.front.map slp
  ⟨u,'a',['n'],u ++ ['A','n']⟩

def insert (p : Port) :=
  EndingChanges.sakhiRun
    {head := p.head,site := p.environment,result := ("anaṅ",(nasal p).old)}

def lengthen (p : Port) :=
  StemLength.nStrongRun {stem := nasal p,ending :=
    if p.ending == .su then (if p.address then .sambuddhi else .su) else .other}

-- connects: Panini.Certified.EndingChanges | Panini.Certified.StemLength | nasal_iff | The actual anaṅ result is the old side of the n-stem lengthening site, excluded in address.
theorem nasal_iff (p : Port) :
    (insert p && lengthen p) = true ↔
      p.lemma = .friend ∧ p.ending = .su ∧ p.address = false := by
  rw [Bool.and_eq_true,insert,lengthen,EndingChanges.exactSakhi.iff_spec,
    StemLength.exactNStrong.iff_spec]
  have pen : StemLength.Penult (nasal p) :=
    ⟨'A',rfl,.inl ⟨rfl,rfl⟩,rfl⟩
  rw [StemLength.NStrong,and_iff_left pen]
  simp only [EndingChanges.Sakhi,EndingChanges.Su,EndingChanges.Gives,StemLength.Strong]
  obtain ⟨l,a,e⟩ := p
  cases l <;> cases a <;> cases e <;> decide

/-! The contact is all that the last operations can inspect. In particular
the lexical identity, number and ṇit flag are no longer accessible. -/
structure Edge where
  front : Form
  last : Phone
  right : Phone
  call : Bool
  deriving Repr, DecidableEq

def prepare (p : Port) : Edge :=
  let f := p.lemma.front
  let r := p.ending.body
  if insert p && lengthen p then ⟨f ++ [.aa],.p .n,r,false⟩
  else if VowelStrength.addressGrade (query p (VowelStrength.change .e)) then
    ⟨f,.p .e,r,true⟩
  else
    let x := if VerbAlternation.lastRun (gradeTrial p) then raised p.lemma else p.lemma.last
    let y := if VowelStrength.plainAu (query p (VowelStrength.replace .au)) then .p .au else r
    ⟨f,x,y,false⟩

/-- Independent phonological target at the contact. Dual au and auṭ
coincide here. The two occurrences of au after sakh- do not. -/
def contact (p : Port) : Edge :=
  let f := p.lemma.front
  match p.ending with
  | .su => if p.address then ⟨f,.p .e,.p .s,true⟩
           else ⟨f ++ [.aa],.p .n,.p .s,false⟩
  | .au | .auT => ⟨f,if p.lemma = .friend then .p .ai else .p .au,.p .au,false⟩
  | .ta => ⟨f,p.lemma.last,.aa,false⟩
  | .nge => ⟨f,p.lemma.last,.p .e,false⟩
  | .ngi => ⟨f,p.lemma.last,if p.lemma = .friend then .p .au else .p .i,false⟩

-- connects: Panini.Certified.EndingChanges | Panini.Certified.VowelStrength | prepared | Resolve anaṅ and the singular address exclusion before the surviving-vowel grade, keeping the transformed locative distinct from a dual.
theorem prepared (p : Port) (h : Live p) : prepare p = contact p := by
  simp only [prepare,nasal_iff,address_iff,grade_iff,locative_iff]
  obtain ⟨l,a,e⟩ := p
  cases e <;> cases l <;> cases a <;>
    simp_all [Live,Nit,Dual,contact,Ending.body,raised,← Bool.not_eq_true,grade_iff]

/-- In particular, the lengthened material handed to the deletion
component is the complete result from the n-stem site in SLP1. -/
theorem nasal_handoff (p : Port) (h : (insert p && lengthen p) = true) :
    ((prepare p).front ++ [(prepare p).last]).map slp = (nasal p).result ∧
    (prepare p).right = .p .s := by
  obtain ⟨l,a,e⟩ := p
  obtain ⟨rfl,rfl,rfl⟩ : l = .friend ∧ e = .su ∧ a = false := (nasal_iff _).mp h
  exact ⟨rfl,rfl⟩

def loss (e : Edge) : LexicalChanges.LossSite :=
  ⟨e.front,e.last,.neither,.su,e.call,e.right,[],e.front ++ [e.last]⟩

def deleteN (e : Edge) : WordEndings.Nominal :=
  {front := e.front, last := e.last, pada := LexicalChanges.loss68 (loss e),
   following := if e.call then .vocSingular else .other, out := e.front}

/-- The n is at a pada edge only after the suffix has disappeared. -/
def close (e : Edge) : Option Form :=
  if e.call then
    if LexicalChanges.loss69 (loss e) then some (loss e).out else none
  else if WordEndings.dropN (deleteN e) then some (deleteN e).out else none

-- connects: Panini.Certified.LexicalChanges | Panini.Certified.WordEndings | close_iff | The exposed final n is deletable only with actual loss of singleton s. A singular vocative instead keeps the stem reached by guṇa.
theorem close_iff (e : Edge) (w : Form) :
    close e = some w ↔
      (e.call = true ∧ LexicalChanges.AddressLoss (loss e) ∧ w = e.front ++ [e.last]) ∨
      (e.call = false ∧ LexicalChanges.EndingLoss (loss e) ∧
        e.last = .p .n ∧ w = e.front) := by
  cases a : e.call <;>
    simp [close,a,LexicalChanges.exactAddress.iff_spec,
      WordEndings.exactDropN.iff_spec,WordEndings.DropNSpec,WordEndings.FinalN,
      deleteN,LexicalChanges.exactEnding.iff_spec,show (loss e).out = e.front ++ [e.last] from rfl,
      and_assoc,eq_comm (a := w)]

def window (e : Edge) (mid : Form) : Sandhi.Window :=
  ⟨.ordinary e.last,.ordinary e.right,true,
    (mid ++ [e.right]).map Sandhi.Letter.ordinary⟩

def before (e : Edge) (mid : Form) :=
  Sandhi.beforeVowel Sandhi.yan (window e mid) ||
  Sandhi.beforeVowel Sandhi.ec (window e mid)

def Joins (e : Edge) (mid : Form) :=
  Sandhi.BeforeVowel Sandhi.yanRows (window e mid) ∨
  Sandhi.BeforeVowel Sandhi.ecRows (window e mid)

theorem before_iff (e : Edge) (mid : Form) :
    before e mid = true ↔ Joins e mid := by
  rw [before,Bool.or_eq_true,Sandhi.exactGlide.iff_spec,Sandhi.exactExpansion.iff_spec]
  rfl

/-- The four possible replacement strings in this fragment. The
candidate is always tested at the received junction. -/
def bridge : Phone → Form
  | .p .ai => [.aa,.p .y]
  | .p .au => [.aa,.p .v]
  | .p .o => [.p .a,.p .v]
  | _ => [.p .y]

def finish (e : Edge) : Option Form :=
  if e.right == .p .s then close e
  else if before e (bridge e.last) then some (e.front ++ bridge e.last ++ [e.right])
  else none

/-- An independent paradigm description in terms of the requested
case, count and lexeme, without reference to a suffix or a test run. -/
def form (i : Input) : Form :=
  let f := i.lemma.front
  if i.count = 2 then
    f ++ [.aa,if i.lemma = .friend then .p .y else .p .v,.p .au]
  else if i.row = .nom then
    f ++ [if i.address then .p .e else .aa]
  else
    let oblique : Form := if i.lemma = .friend then [.p .y] else [.p .a,.p .v]
    let final : Phone := if i.row = .instr then .aa else if i.row = .dat then .p .e
      else if i.lemma = .friend then .p .au else .p .i
    f ++ oblique ++ [final]

/-- A readable interface for the form appropriate to a port. -/
def read (p : Port) : Input :=
  ⟨p.lemma,p.ending.slot.1,if p.ending.slot.2 = .du then 2 else 1,p.address⟩

theorem read_back (i : Input) (p : Port) (h : Issued i p) : read p = i := by
  obtain ⟨l,c,k,a⟩ := i
  obtain ⟨e,⟨u,v,_⟩,rfl⟩ := h
  cases e <;> simp [Ending.slot,Nominal.Numbered] at u v <;> subst c <;> subst k <;> rfl

theorem closed (f : Form) :
    close ⟨f ++ [.aa],.p .n,.p .s,false⟩ = some (f ++ [.aa]) ∧
    close ⟨f,.p .e,.p .s,true⟩ = some (f ++ [.p .e]) := by
  constructor
  · apply (close_iff ..).mpr
    exact .inr ⟨rfl,⟨.inl ⟨rfl,.inl rfl⟩,rfl,rfl,rfl⟩,rfl,rfl⟩
  · apply (close_iff ..).mpr
    exact .inl ⟨rfl,⟨rfl,.inl rfl,rfl,rfl⟩,rfl⟩

/-- Both halves of the contact, including a substituted ending, must
survive the membership check in the appropriate sound relation. -/
theorem joins (p : Port) (h : p.ending ≠ .su) :
    before (contact p) (bridge (contact p).last) = true := by
  rw [before_iff]
  have vowel : Sandhi.Ac (.ordinary (contact p).right) := by
    obtain ⟨l,a,e⟩ := p
    cases e <;> cases l <;> cases a <;> first
      | exact (h rfl).elim
      | exact .inr (.inl (by decide))
      | exact .inl (by decide)
  have hit : (contact p).last = .p .i ∨ (contact p).last = .p .ai ∨
      (contact p).last = .p .o ∨ (contact p).last = .p .au := by
    obtain ⟨l,a,e⟩ := p
    cases e <;> cases l <;> cases a <;> first | exact (h rfl).elim | decide
  rcases hit with u|u|u|u
  · refine .inl ⟨rfl,vowel,.i,[Sandhi.basic .y],?_,by decide,?_⟩ <;>
      simp [window,u,bridge,Sandhi.Letter.base,B126.Phone.radical,Sandhi.basic]
  · refine .inr ⟨rfl,vowel,.ai,[Sandhi.aa,Sandhi.basic .y],?_,by decide,?_⟩ <;>
      simp [window,u,bridge,Sandhi.Letter.base,B126.Phone.radical,Sandhi.aa,Sandhi.basic]
  · refine .inr ⟨rfl,vowel,.o,[Sandhi.basic .a,Sandhi.basic .v],?_,by decide,?_⟩ <;>
      simp [window,u,bridge,Sandhi.Letter.base,B126.Phone.radical,Sandhi.basic]
  · refine .inr ⟨rfl,vowel,.au,[Sandhi.aa,Sandhi.basic .v],?_,by decide,?_⟩ <;>
      simp [window,u,bridge,Sandhi.Letter.base,B126.Phone.radical,Sandhi.aa,Sandhi.basic]

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.Sandhi | finished | The graded diphthong gives āy or āv at the real dual ending, while oblique i or o gives y or av.
theorem finished (p : Port) (h : Live p) : finish (prepare p) = some (form (read p)) := by
  rw [prepared p h]
  by_cases u : p.ending = .su
  · obtain ⟨l,a,e⟩ := p
    change e = .su at u
    subst e
    cases a
    · exact (closed l.front).1
    · exact (closed l.front).2
  · have v := joins p u
    have ne : (contact p).right ≠ .p .s := by
      obtain ⟨l,a,e⟩ := p
      cases e <;> cases l <;> cases a <;> first | exact (u rfl).elim | decide
    simp only [finish,beq_iff_eq,ne,if_false,v,if_true]
    obtain ⟨l,a,e⟩ := p
    cases e <;> cases l <;> cases a <;> first | exact (u rfl).elim | rfl

def attachment : Pass Input Unit Port where
  accepts := Domain
  allows i _ p := Issued i p
  run i := (select i).toList.map fun p => ((),p)
  checked := by
    rintro i ⟨⟩ p
    simp [Option.mem_def,selected]
  progress := by
    intro i
    rw [admissible]
    simp

def continueAt (p : Port) : List (Edge × Form) :=
  if live p then
    let e := prepare p
    (finish e).toList.map fun w => (e,w)
  else []

def Realized (p : Port) (e : Edge) (w : Form) :=
  Live p ∧ e = contact p ∧ w = form (read p)

theorem continued (p : Port) (e : Edge) (w : Form) :
    (e,w) ∈ continueAt p ↔ Realized p e w := by
  by_cases h : Live p
  · simp only [continueAt,live_iff,h,if_true,finished p h]
    rw [prepared p h]
    simp [Realized,h,eq_comm (a := e),eq_comm (a := w)]
  · simp [continueAt,live_iff,h,Realized]

def inflection : Pass Port Edge Form where
  accepts := Live
  allows := Realized
  run := continueAt
  checked := continued
  progress _ := ⟨fun h => ⟨_,_,h,rfl,rfl⟩,fun ⟨_,_,h,_,_⟩ => h⟩

theorem safe : attachment.Feeds inflection := by
  intro i _ p h
  change Issued i p at h
  obtain ⟨_,⟨_,_,a⟩,rfl⟩ := h
  exact a

def grammar := attachment.chain inflection safe
def run (i : Input) := grammar.outputs i

-- connects: Panini.Whole.Attachment | Panini.Certified.EndingChanges | history | The selected numbered ending reaches its own changed stem and is retained as evidence through the last contact.
theorem history (i : Input) (p : Port) (e : Edge) (w : Form) :
    (((),p,e),w) ∈ grammar.run i ↔
      Issued i p ∧ e = contact p ∧ w = form i := by
  rw [grammar.checked]
  change Issued i p ∧ Realized p e w ↔ _
  refine and_congr_right fun h => ?_
  rw [Realized,read_back i p h,and_iff_right (show Live p from safe i () p h)]

-- connects: Panini.Whole.Attachment | Panini.Certified.Sandhi | complete | Read case and count through the ṇit and oblique alternatives to an independent full phoneme criterion.
theorem complete (i : Input) (w : Form) : w ∈ run i ↔ Domain i ∧ w = form i := by
  rw [run,Pass.outputs,List.mem_map,admissible]
  constructor
  · rintro ⟨⟨⟨⟨⟩,p,e⟩,o⟩,m,rfl⟩
    obtain ⟨h,_,k⟩ := (history ..).mp m
    exact ⟨⟨_,h⟩,k⟩
  · rintro ⟨⟨p,h⟩,rfl⟩
    exact ⟨(((),p,contact p),form i),(history ..).mpr ⟨h,rfl,rfl⟩,rfl⟩

theorem progress (i : Input) : Domain i ↔ ∃ w, w ∈ run i := by
  exact ⟨fun h => ⟨form i,(complete ..).mpr ⟨h,rfl⟩⟩,fun ⟨_,h⟩ => ((complete ..).mp h).1⟩

/-- Termination is structural. Selection is one option, followed by
a fixed number of tests and one optional contact. No derivation loops
back from a changed ending into selection. Even histories have size ≤ 1. -/
theorem bound (i : Input) : (grammar.run i).length ≤ 1 := by
  change ((attachment.run i).flatMap _).length ≤ 1
  cases s : select i with
  | none => simp [attachment,s]
  | some p =>
    simp [attachment,s,inflection,continueAt]
    split <;> simp
    cases finish (prepare p) <;> simp

def words (i : Input) := (run i).map spell

theorem friends :
    words ⟨.friend,.nom,1,false⟩ = ["sakhā"] ∧
    words ⟨.friend,.nom,1,true⟩ = ["sakhe"] ∧
    words ⟨.friend,.nom,2,false⟩ = ["sakhāyau"] ∧
    words ⟨.friend,.acc,2,false⟩ = ["sakhāyau"] ∧
    words ⟨.friend,.instr,1,false⟩ = ["sakhyā"] ∧
    words ⟨.friend,.dat,1,false⟩ = ["sakhye"] ∧
    words ⟨.friend,.loc,1,false⟩ = ["sakhyau"] := by decide

theorem parallel :
    words ⟨.ox,.nom,2,false⟩ = ["gāvau"] ∧
    words ⟨.ox,.acc,2,false⟩ = ["gāvau"] ∧
    words ⟨.ox,.instr,1,false⟩ = ["gavā"] ∧
    words ⟨.ox,.dat,1,false⟩ = ["gave"] ∧
    words ⟨.ox,.loc,1,false⟩ = ["gavi"] := by decide

theorem contrast :
    let a : Port := ⟨.friend,false,.au⟩
    let b : Port := ⟨.friend,false,.ngi⟩
    (prepare a).right = (prepare b).right ∧
    mark a = true ∧ mark b = false ∧
    (prepare a).last ≠ (prepare b).last ∧
    "sakhāyau" ∉ words (read b) ∧ "sakhyau" ∉ words (read a) ∧
    "sakhā" ∉ words ⟨.friend,.nom,1,true⟩ ∧
    "gavau" ∉ words ⟨.ox,.acc,2,false⟩ := by decide

theorem rejected :
    run ⟨.friend,.nom,0,false⟩ = [] ∧
    run ⟨.friend,.loc,2,false⟩ = [] ∧
    run ⟨.friend,.instr,1,true⟩ = [] ∧
    run ⟨.ox,.nom,1,false⟩ = [] ∧
    run ⟨.friend,.acc,1,false⟩ = [] := by decide

end Panini.Whole.FriendStem
