import Panini.Whole.BhujVoice
import Panini.Certified.NominalBases
import Panini.Certified.StemChanges
import Panini.Certified.Augments
import Panini.Certified.WordIdentity

/-!
# The two nasals of bhañj and the competing ktvā environments

Unprefixed, ordinary, underived forms. Inputs specify either agent laṭ
(parasmaipada, third person, one or two, rudhādi bhañj only) or a previously
licensed ktvā. The four lexical keys are bhañj in breaking, syandū, divādi
naś and vañcu in deception immediately before ktvā without an intervening
ṇi. Their upadeśa features are lexical inputs. We do not infer a voice,
license the gerund's syntax or select between homonyms. Output is internal
SLP1 through nasal editing and attachment. In particular n is dental,
j is still j, and tas still has s. No tripādī, pitch or external sandhi.

The Tattvabodhinī on 6.4.23 explains why the loss of a in śnam does
not license a second nasal loss in the weak stem. We take its asiddhatva
analysis, with the same ending supporting 6.4.111 and 6.4.24.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.23.htm
Kāśikā 6.4.22–24, 31–32, 111, including the two reasons for retention
in syand and the two aniṭ alternatives for bhañj and naś.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
Nyāsa on the input num of naś and Kāśikā on the vañcu contrast.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.32.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.24.htm
Kāśikā 7.2.10, 35, 44, 45 and 56 for the iṭ environment.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
-/

namespace Panini.Whole.LostNasal

open Batch Certified Derivation
open StemChanges (Text)

/-! The common consumer distinguishes what it may read from what survives.
The absence of any nasal prescription preserves the latter. -/
structure Frame where
  seen : Text
  current : Text
  ending : Text
  marks : Text
  ktva : Bool
  it : Bool
  deriving DecidableEq

def focus (f : Frame) (w : Text) : StemChanges.Middle :=
  {left := f.seen.dropLast.dropLast,penult := f.seen.dropLast.getLast?.getD '?',
   last := f.seen.getLast?.getD '?',out := w,
   following :=
    {tag := if f.ktva then .ktva else .other,sounds := f.ending,
     marks := f.marks,it := f.it,secondary := f.ktva}}

def thin (f : Frame) := (focus f []).left ++ [(focus f []).last]
def full (f : Frame) := (focus f []).left ++ ['n',(focus f []).last]

inductive Cause where
  | blocked | optional | deleted | quiet
  deriving DecidableEq

open StemChanges in
def Edited (f : Frame) (c : Cause) (w : Text) :=
  (c = .blocked ∧ TwoGerunds (focus f w)) ∨
  ((¬∃ z, TwoGerunds (focus f z)) ∧
    ((c = .optional ∧ OptionalGerund (focus f w) ∧ Retain (focus f w)) ∨
     (c = .deleted ∧ RegularN (focus f w)) ∨
     (c = .quiet ∧ (¬∃ z, RegularN (focus f z)) ∧ w = f.current)))

open StemChanges in
def block (f : Frame) := edit twoGerunds .keep (focus f (full f))
open StemChanges in
def optionN (f : Frame) := edit optionalGerund .both (focus f (full f))
open StemChanges in
def loss (f : Frame) := edit Middle.applicable .drop (focus f (thin f))

def edits (f : Frame) : List (Cause × Text) :=
  if block f then [(.blocked,full f)]
  else (if optionN f then [(.optional,full f)] else []) ++
       (if loss f then [(.deleted,thin f)] else [(.quiet,f.current)])

open StemChanges in
theorem block_iff (f : Frame) (z : Text) :
    TwoGerunds (focus f z) ↔ block f ∧ z = full f := by
  rw [block,exactGerunds.iff_spec]
  constructor
  · intro h
    have e : z = full f := h.2.2.2.2
    subst z
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact h

open StemChanges in
theorem optional_iff (f : Frame) (z : Text) :
    OptionalGerund (focus f z) ∧ Retain (focus f z) ↔ optionN f ∧ z = full f := by
  rw [optionN,exactOptionalGerund.iff_spec]
  change OptionalGerund (focus f z) ∧ z = full f ↔ _
  constructor <;> rintro ⟨h,rfl⟩ <;> exact ⟨h,rfl⟩

open StemChanges in
theorem loss_iff (f : Frame) (z : Text) :
    RegularN (focus f z) ↔ loss f ∧ z = thin f := by
  rw [loss,exactRegularN.iff_spec]
  constructor
  · intro h
    have e : z = thin f := h.2.2.2
    subst z
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact h

theorem edits_iff (f : Frame) (c : Cause) (w : Text) :
    (c,w) ∈ edits f ↔ Edited f c w := by
  simp only [Edited,block_iff,optional_iff,loss_iff,exists_and_left,exists_eq',and_true]
  cases a : block f <;> cases b : optionN f <;> cases d : loss f <;>
    simp [edits,a,b,d,and_assoc]

def editPass : Pass Frame Cause Text where
  accepts _ := True
  allows f c z := ∃ w, Edited f c w ∧ z = w ++ f.ending
  run f := (edits f).map fun p => (p.1,p.2 ++ f.ending)
  checked f c z := by
    simp only [List.mem_map,Prod.exists,Prod.mk.injEq,edits_iff]
    constructor
    · rintro ⟨_,w,h,rfl,rfl⟩
      exact ⟨w,h,rfl⟩
    · rintro ⟨w,h,rfl⟩
      exact ⟨c,w,h,rfl,rfl⟩
  progress f := by
    refine iff_of_true trivial ?_
    have h : edits f ≠ [] := by
      cases a : block f <;> cases b : optionN f <;> cases d : loss f <;>
        simp [edits,a,b,d]
    obtain ⟨⟨c,w⟩,hw⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨c,_,w,(edits_iff ..).mp hw,rfl⟩

/-! Marked gerund. Short u and long ū are separate lexical annotations.
The same inserted i controls both the kit prohibition and the onset test
for num. A further kit option can reinstate deletion in augmented vañcu. -/
inductive Root where
  | bhanj | syand | nash | vanc
  deriving DecidableEq

def lexical : Root → List Sound
  | .bhanj => [.bh,.a,.n,.j]
  | .syand => [.s,.y,.a,.n,.d]
  | .nash => [.n,.a,.«ś»]
  | .vanc => [.v,.a,.n,.c]

def text (r : Root) := (lexical r).map B175.code

def tail (i : Bool) :=
  if i then 'i' :: Bhuj.slp .ktva else Bhuj.slp .ktva

def proposal (r : Root) (i : Bool) : AugmentChoices.Query :=
  {root := String.mk (text r),onset := Bhuj.initial .ktva,tail := Bhuj.rest .ktva,
   out := tail i,affix := .ktva,
   category := if Absolutives.assigns (Bhuj.designation .ktva) .ardhadhatuka then .ardha else .other,
   gana := match r with | .syand => 1 | .bhanj => 7 | .nash => 4 | .vanc => 10,
   markers := match r with | .syand => ['U'] | .vanc => ['u'] | _ => []}

def veto (r : Root) : AugmentBans.Input :=
  {root := .lex (String.mk (text r)),host := String.mk (text r),
   affix := .krt "ktvā",suffix := Bhuj.suffixText .ktva,
   citation := if r = .bhanj then some ⟨[.c "bh"],.a,["n","j"],.low⟩ else none}

open AugmentChoices in
def admission (r : Root) (i : Bool) :=
  let q := proposal r i
  svaratiRun q || radhadiRun q || uditRun q ||
    (!i && AugmentBans.run AugmentBans.low (AugmentBans.trial (veto r)))

open AugmentChoices in
def Augmentation (r : Root) (i : Bool) :=
  Bhuj.Affix .ktva ∧ DefaultIt (proposal r true) ∧
    (Svarati (proposal r i) ∨ Radhadi (proposal r i) ∨ Udit (proposal r i) ∨
     (i = false ∧ AugmentBans.Low (AugmentBans.trial (veto r))))

open AugmentChoices in
theorem admission_iff (r : Root) (i : Bool) : admission r i ↔ Augmentation r i := by
  have d : DefaultIt (proposal r true) := (exactDefault.iff_spec _).mp rfl
  simp [admission,Augmentation,Bhuj.affix,d,exactSvarati.iff_spec,exactRadhadi.iff_spec,
    exactUdit.iff_spec,AugmentBans.exactLow.iff_spec,or_assoc]

def request (r : Root) (i k : Bool) : WordIdentity.Request :=
  ⟨some {entry := if r = .vanc then .vanc else .other,phonemes := lexical r},
   .ktva,(Bhuj.suppress i).front,.other,if k then .kit else .nonKit⟩

open WordIdentity in
def marked (r : Root) (i k : Bool) :=
  answer [.ktva] (fun v _ => entryIn [.vanc,.lunc,.rt] v) true (request r i k) ||
    (k == ((Bhuj.tags .ktva).contains 'k' && !Retention.suppress (Bhuj.suppress i)))

open WordIdentity in
def Marking (r : Root) (i k : Bool) :=
  BothKtva Bend (request r i k) ∨
    (k = true ↔ 'k' ∈ Bhuj.tags .ktva ∧ ¬Retention.setKtva (Bhuj.suppress i))

open WordIdentity in
theorem marked_iff (r : Root) (i k : Bool) : marked r i k ↔ Marking r i k := by
  rw [marked,Bool.or_eq_true,exactBend.iff_spec,Marking]
  apply or_congr Iff.rfl
  rw [← Retention.exactLoss.iff_spec]
  cases k <;> cases i <;> decide

def numSite (r : Root) (i : Bool) : Augments.Site :=
  let b := (lexical r).map B163.Phone.listed
  {root := if r = .nash then .nash else .other,body := b,suffix := .other,it := i,
   sounds := Augments.Affix.ktva.sounds,output := B163.num b}

def spell (s : B163.Stem) : Text := s.map fun p =>
  match p with | .aa => 'A' | _ => B175.code p.base

def nasal (r : Root) (i : Bool) :=
  let q := numSite r i
  if Augments.masjRun q then spell q.output else text r

def Prepared (r : Root) (i : Bool) (b : Text) :=
  let q := numSite r i
  spell q.following = tail i ∧
    ((Augments.MasjNash q ∧ b = spell q.output) ∨ (¬Augments.MasjNash q ∧ b = text r))

theorem nasal_iff (r : Root) (i : Bool) (b : Text) : Prepared r i b ↔ b = nasal r i := by
  have same : spell (numSite r i).following = tail i := by cases i <;> rfl
  simp only [Prepared,same,true_and,← Augments.exactMasj.iff_spec,nasal]
  cases h : Augments.masjRun (numSite r i) <;> simp

def gerundFrame (i k : Bool) (b : Text) : Frame :=
  ⟨b,b,tail i,if k then Bhuj.tags .ktva else [],true,i⟩

def Gerund (r : Root) (i k : Bool) (f : Frame) :=
  Augmentation r i ∧ Marking r i k ∧
    ∃ b, Prepared r i b ∧ f = gerundFrame i k b

def gerunds (r : Root) : List ((Bool × Bool) × Frame) :=
  ([(false,true),(false,false),(true,true),(true,false)] : List (Bool × Bool)).filterMap
    fun (i,k) => if admission r i && marked r i k then
      some ((i,k),gerundFrame i k (nasal r i)) else none

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.WordIdentity | gerunds_iff | Resolve the iṭ alternatives and the effective k of the same ktvā before testing num.
-- connects: Panini.Certified.Retention | Panini.Certified.Augments | gerunds_iff | Feed the same intervening augment to the marker prohibition and to the jhal test.
theorem gerunds_iff (r : Root) (i k : Bool) (f : Frame) :
    ((i,k),f) ∈ gerunds r ↔ Gerund r i k f := by
  have allPairs (a b : Bool) :
      (a,b) ∈ [(false,true),(false,false),(true,true),(true,false)] := by
    cases a <;> cases b <;> decide
  simp only [gerunds,List.mem_filterMap,Prod.exists,allPairs,true_and,Gerund,nasal_iff,
    exists_eq_left,← admission_iff,← marked_iff]
  constructor
  · rintro ⟨a,b,h⟩
    split at h
    · rename_i yes
      obtain ⟨e,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨(Bool.and_eq_true _ _).mp yes |>.1,(Bool.and_eq_true _ _).mp yes |>.2,rfl⟩
    · contradiction
  · rintro ⟨hi,hk,rfl⟩
    exact ⟨i,k,by simp [hi,hk]⟩

/-! For the finite branch both forms begin with the same placed śnam.
Keep the final s of tas, and recover the lost p of tip from its log. -/
inductive Size where
  | one | two
  deriving DecidableEq

def number : Size → B018.Vacana
  | .one => .eka
  | .two => .dvi

def log (n : Size) :=
  Markers.ending .parasmai (Grammar.Personal.slot ⟨.prathama,number n⟩)

def citation (n : Size) := Markers.spell (Markers.source (log n))
def ending (n : Size) := (Markers.spell (Markers.audible (log n))).toList

def designation (n : Size) : Absolutives.Designation :=
  {basis := .dhatoh,personal := some (.lat,
    ⟨.parasmai,.third,if n = .one then .sg else .du⟩),
   markers := (Markers.spell (Markers.deleted (log n))).toList,out := [.sarvadhatuka]}

def strength (n : Size) : Retention.Request :=
  {left := [],suffix := .other,front := .ordinary .t,result := .asNg,
   classes := if Absolutives.assigns (designation n) .sarvadhatuka then (designation n).out else [],
   markers := if Eti.p ∈ Markers.deleted (log n) then [.p] else []}

def signs (n : Size) : Text := if Retention.fromClass (strength n) then ['N'] else ['p']

def Ending (n : Size) :=
  Agreement.Valid .parasmai (Agreement.make .parasmai .prathama (number n)) ∧
  citation n = (Agreement.make .parasmai .prathama (number n)).citation ∧
  Absolutives.SarvaSpec (designation n) ∧
  (Retention.classSpec (strength n) ↔ n = .two) ∧
  ((n = .one ∧ Markers.deleted (log n) = [Eti.p] ∧ ending n = ['t','i']) ∨
   (n = .two ∧ Markers.deleted (log n) = [] ∧ ending n = ['t','a','s']))

theorem ending_ok (n : Size) : Ending n := by
  refine ⟨Agreement.valid ..,?_,(Absolutives.exactSarva.iff_spec _).mp ?_,?_,?_⟩
  · cases n <;> rfl
  · cases n <;> rfl
  · rw [← Retention.exactClass.iff_spec]
    cases n <;> decide
  · cases n
    · exact Or.inl ⟨rfl,rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl,rfl⟩

def input (n : Size) : PastStems.Input :=
  {root := .lex "bhañj",form := .vocalized [.c "bh"] .a ["n","j"],gana := .rudh,
   current := none,next := .other (citation n),
   sarva := Absolutives.assigns (designation n) .sarvadhatuka}

def placed (n : Size) :=
  PastStems.shape (input n) [.c "bh",.v .a] [.c "n",.c "j"] .snam

def encode : PastStems.Sound → Char
  | .c "bh" => 'B'
  | .v .a => 'a'
  | .c "n" => 'n'
  | .c "j" => 'j'
  | _ => '?'

def boundary (p : PastStems.Word) (w : Text) : StemChanges.NaBoundary :=
  ⟨p.left.map encode,if p.slot = .snam then .snam else .lexical,p.right.map encode,w⟩

def join (p : PastStems.Word) :=
  p.left.map encode ++ BhujVoice.signBody ++ (p.right.map encode).tail

open ItMarkers in
def Sign :=
  startSpec lashakuSpec
    {domain := .affix false false,text := BhujVoice.teaching,pos := 0,span := [.c .sh]} ∧
  finalSpec {domain := .affix false false,text := BhujVoice.teaching,pos := 3,span := [Bhuj.ma]} ∧
  deletionSpec ⟨[.it (.c .sh) [],.sound BhujVoice.dental,.sound (B008.oral .a),.it Bhuj.ma []],
    Markers.audible BhujVoice.signLog⟩ ∧ Markers.source BhujVoice.signLog = BhujVoice.teaching

theorem sign_ok : Sign := by
  obtain ⟨_,a,b,c,d,_⟩ := BhujVoice.sign_ok .parasmai
  exact ⟨a,b,c,d⟩

theorem placement_iff (n : Size) (p : PastStems.Word) :
    PastStems.Rudhadi ⟨input n,p⟩ ↔ p = placed n := by
  have h : PastStems.infixSnam (input n) = [placed n] := by cases n <;> rfl
  rw [← PastStems.exactRudhadi.iff_spec,PastStems.run,List.contains_iff_mem,h,List.mem_singleton]

theorem join_iff (n : Size) (w : Text) :
    StemChanges.PostInfix (boundary (placed n) w) ↔ w = join (placed n) := by
  rw [← StemChanges.exactInfix.iff_spec]
  change (true && w == join (placed n)) = true ↔ _
  simp

def inside (n : Size) (w z : Text) : StemElisions.AInside :=
  ⟨w.take 2,.snam,(w.drop 2).take 2,w.drop 4,
   {sounds := ending n,marks := signs n,series := .sarva},z⟩

def short (w : Text) := w.take 3 ++ w.drop 4

def view (w z seen : Text) : NominalBases.Visibility :=
  ⟨⟨6,4,111⟩,⟨6,4,24⟩,1,1,.other,.other,w,z,seen,z⟩

def readAt (w z : Text) :=
  if NominalBases.hide (view w z z) then w else z

def finiteFrame (n : Size) (seen z : Text) : Frame :=
  ⟨seen,z,ending n,signs n,false,false⟩

def reduce (n : Size) (w : Text) :=
  let z := short w
  if StemElisions.aInside (inside n w z) then finiteFrame n (readAt w z) z
  else finiteFrame n w w

def Reduced (n : Size) (w : Text) (f : Frame) :=
  (∃ z s, StemElisions.AInsideChange (inside n w z) ∧
    NominalBases.View (view w z s) ∧ f = finiteFrame n s z) ∨
  ((¬∃ z, StemElisions.AInsideChange (inside n w z)) ∧ f = finiteFrame n w w)

theorem seen_iff (w z s : Text) :
    NominalBases.View (view w z s) ↔ s = readAt w z := by
  rw [← NominalBases.exactView.iff_spec,NominalBases.inspect]
  change ((s,z) == (readAt w z,z)) = true ↔ _
  simp

theorem reduced_iff (n : Size) (f : Frame) :
    Reduced n (join (placed n)) f ↔ f = reduce n (join (placed n)) := by
  let w := join (placed n)
  have step (z : Text) : StemElisions.AInsideChange (inside n w z) ↔
      StemElisions.aInside (inside n w (short w)) ∧ z = short w := by
    rw [← StemElisions.exactAInside.iff_spec]
    cases n
    · exact iff_of_false (fun h => Bool.false_ne_true h) (fun h => Bool.false_ne_true h.1)
    · change (true && (z == short w)) = true ↔ true = true ∧ z = short w
      simp
  change Reduced n w f ↔ f = reduce n w
  simp only [Reduced,step,seen_iff,exists_eq_left,exists_and_left,exists_eq',and_true]
  cases h : StemElisions.aInside (inside n w (short w)) <;> simp [reduce,h]

def FiniteStem (n : Size) (f : Frame) :=
  Ending n ∧ Sign ∧ ∃ p w, PastStems.Rudhadi ⟨input n,p⟩ ∧
    p.left.map encode ++ p.right.map encode = text .bhanj ∧
    StemChanges.PostInfix (boundary p w) ∧ Reduced n w f

def finite (n : Size) :=
  (PastStems.infixSnam (input n)).filterMap fun p =>
    let w := join p
    if StemChanges.joinNa (boundary p w) then some (reduce n w) else none

-- connects: Panini.Certified.PastStems | Panini.Certified.StemChanges | finite_iff | Remove the lexical n immediately following the placed and stripped class infix.
-- connects: Panini.Certified.StemElisions | Panini.Certified.NominalBases | finite_iff | Preserve the pre-elision reading for the later nasal test with the same supporting ending.
theorem finite_iff (n : Size) (f : Frame) :
    f ∈ finite n ↔ FiniteStem n f := by
  have h : finite n = [reduce n (join (placed n))] := by cases n <;> rfl
  have t : (placed n).left.map encode ++ (placed n).right.map encode = text .bhanj := rfl
  simp only [h,List.mem_singleton,FiniteStem,ending_ok,sign_ok,true_and,placement_iff,
    exists_and_left,exists_eq_left,t,join_iff,reduced_iff]

/-- Re-reading the actual shortened stem instead of the permitted one would
erroneously authorize deletion of the surviving infix n before tas. -/
theorem opacity :
    ∃ f, FiniteStem .two f ∧ f.current = "Banj".toList ∧ f.seen = "Banaj".toList ∧
      (¬∃ z, StemChanges.RegularN (focus f z)) ∧
      StemChanges.RegularN (focus {f with seen := f.current} "Baj".toList) := by
  refine ⟨reduce .two (join (placed .two)),(finite_iff ..).mp (List.mem_singleton_self _),
    rfl,rfl,?_,(StemChanges.exactRegularN.iff_spec _).mp rfl⟩
  rintro ⟨z,h⟩
  exact Bool.false_ne_true ((loss_iff ..).mp h).1

/-! Joint interface. Preserve the entire intermediate record so suppression,
veto, optional retention and mere absence of a rule can be distinguished. -/
inductive Input where
  | present (r : Root) (n : Size)
  | earlier (r : Root)

abbrev History := Sum Size (Bool × Bool)
abbrev Trace := History × Frame × Cause

def Domain : Input → Prop
  | .present r _ => r = .bhanj
  | .earlier _ => True

def Analysis : Input → History → Frame → Prop
  | .present r n, .inl m, f => r = .bhanj ∧ m = n ∧ FiniteStem n f
  | .earlier r, .inr (i,k), f => Gerund r i k f
  | _, _, _ => False

def prepare : Input → List (History × Frame)
  | .present r n =>
    if r = .bhanj then (finite n).map (fun f => (.inl n,f)) else []
  | .earlier r => (gerunds r).map fun p => (.inr p.1,p.2)

theorem prepare_iff (x : Input) (t : History) (f : Frame) :
    (t,f) ∈ prepare x ↔ Analysis x t f := by
  cases x with
  | present r n =>
    by_cases h : r = .bhanj <;> cases t <;> simp [prepare,h,Analysis,finite_iff,eq_comm]
    exact and_comm
  | earlier r =>
    cases t with
    | inl n => simp [prepare,Analysis]
    | inr p =>
      obtain ⟨i,k⟩ := p
      simp [prepare,Analysis,Prod.exists,gerunds_iff]

theorem live (x : Input) : Domain x ↔ prepare x ≠ [] := by
  cases x with
  | present r n =>
    have h : finite n ≠ [] := by
      have p : finite n = [reduce n (join (placed n))] := by cases n <;> rfl
      simp [p]
    by_cases k : r = .bhanj <;> simp [Domain,prepare,h,k]
  | earlier r =>
    have h : gerunds r ≠ [] := by cases r <;> exact List.cons_ne_nil _ _
    simp [Domain,prepare,h]

def sourcePass : Pass Input History Frame where
  accepts := Domain
  allows := Analysis
  run := prepare
  checked := prepare_iff
  progress x := by
    rw [live]
    simp only [← prepare_iff]
    constructor
    · intro h
      obtain ⟨⟨t,f⟩,m⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨t,f,m⟩
    · rintro ⟨t,f,m⟩ h
      rw [h] at m
      contradiction

def grammar : Pass Input Trace Text :=
  sourcePass.chain editPass (fun _ _ _ _ => trivial)

def Derivation (x : Input) (t : Trace) (w : Text) :=
  Analysis x t.1 t.2.1 ∧ ∃ z, Edited t.2.1 t.2.2 z ∧ w = z ++ t.2.1.ending

-- connects: Panini.Certified.StemChanges | Panini.Certified.NominalBases | path_iff | Resolve ordinary and exceptional nasal loss on the permitted reading while attaching the actual ending to the retained state.
-- connects: Panini.Certified.WordIdentity | Panini.Certified.StemChanges | path_iff | A reinstated k can license deletion even when iṭ has intervened.
theorem path_iff (x : Input) (t : Trace) (w : Text) :
    (t,w) ∈ grammar.run x ↔ Derivation x t w :=
  grammar.checked x t w

def words (x : Input) := (grammar.outputs x).map String.mk

theorem words_iff (x : Input) (s : String) :
    s ∈ words x ↔ ∃ t, Derivation x t s.toList := by
  have eq (w : Text) : String.mk w = s ↔ w = s.toList := by
    constructor
    · rintro rfl
      rfl
    · rintro rfl
      rfl
  simp only [words,List.mem_map,eq,exists_eq_right,Pass.realizes]
  rfl

theorem progress (x : Input) : Domain x ↔ ∃ t w, Derivation x t w :=
  grammar.progress x

theorem continues {x : Input} {t : History} {f : Frame} (h : (t,f) ∈ prepare x) :
    ∃ c w, ((t,f,c),w) ∈ grammar.run x :=
  sourcePass.continues editPass (fun _ _ _ _ => trivial) h

/-- Fixed passes over finite lists. The product of the two local branch
bounds overestimates the search because iṭ blocks num in naś and the
second kit analysis only branches at vañcu, where 6.4.32 cannot apply. -/
theorem bounded (x : Input) :
    (prepare x).length ≤ 3 ∧ (grammar.run x).length ≤ 3 ∧
    (Domain x ↔ (grammar.run x).length > 0) := by
  cases x with
  | present r n => cases r <;> cases n <;> simp only [Domain] <;> decide
  | earlier r => cases r <;> simp only [Domain] <;> decide

theorem examples :
    words (.present .bhanj .one) = ["Banajti"] ∧
    words (.present .bhanj .two) = ["Banjtas"] ∧
    words (.earlier .bhanj) = ["BanjtvA","BajtvA"] ∧
    words (.earlier .syand) = ["syandtvA","syanditvA"] ∧
    words (.earlier .nash) = ["nanStvA","naStvA","naSitvA"] ∧
    words (.earlier .vanc) = ["vactvA","vacitvA","vancitvA"] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def reasons (r : Root) :=
  (grammar.run (.earlier r)).map fun p => (p.1.1,p.1.2.2)

theorem why_kept :
    reasons .syand = [(.inr (false,true),.blocked),(.inr (true,false),.quiet)] ∧
    reasons .vanc = [(.inr (false,true),.deleted),(.inr (true,true),.deleted),
      (.inr (true,false),.quiet)] := ⟨rfl,rfl⟩

theorem controls :
    words (.present .vanc .one) = [] ∧
    "Bananjti" ∉ words (.present .bhanj .one) ∧
    "Bajtas" ∉ words (.present .bhanj .two) ∧
    "BanajtvA" ∉ words (.earlier .bhanj) ∧
    "syadtvA" ∉ words (.earlier .syand) ∧
    "nanSitvA" ∉ words (.earlier .nash) ∧
    "vanctvA" ∉ words (.earlier .vanc) := by
  repeat' apply And.intro
  all_goals decide

end Panini.Whole.LostNasal
