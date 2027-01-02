import Panini.Certified.RootDoubling
import Panini.Certified.Retention
import Panini.Certified.StemElisions
import Panini.Certified.RootChanges
import Panini.Certified.RootFormation
import Panini.Certified.AgreementEndings
import Panini.Certified.Feminines
import Panini.Certified.GradeLocus
import Panini.Certified.VerbAlternation
import Panini.Certified.ConsonantChoice
import Panini.Grammar.Phonemes

/-!
# Effective affixes and lexical exceptions in the last pāda of chapter seven

Each projection has its own input type. We take the verbal or nominal
analysis, register and lexical key as given. Endings are distinguished by
their *derivation* as well as the sounds they expose. The operations here
do not normalize strings. Inverse lookup is limited to the named
Vedic citations in the last section.

## The right edge of tās

Join the formation of tāsi at 3.1.33 to the ordered substitutes rau and
ras of 2.4.85 and to e and se of 3.4.79–80. The fragment covers third
dual and plural in either pada and first and second singular middle.
In particular a bare ending e and the final e of se behave differently.
The input left part is the already adjusted radical through any iṭ.
Return the whole word through this junction, before final-s treatment.
Other slots including the separate ḍā operation are outside this query.

See the readings of RootChanges, RootFormation and AgreementEndings,
and Kāśikā and Nyāsa on
[51](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.51.htm)
and [52](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.52.htm).
NearTime stops at the marked future ending in this branch. VedicAugment
treats the second singular of particular roots and the other edge of tās.
-/

namespace Panini.Whole.RepeatedAffix

open Batch Certified
open Batch.B126 (Phone Form)
open Certified.RepeatedBase

structure Future where
  frame : RootFormation.Frame
  left : Form
  tin : RootChanges.Tin

def cell (t : RootChanges.Tin) : AgreementEndings.Cell :=
  ⟨.lut,if t.pada = .atmane then .atma else .para,
    match t.person with
    | .prathama => .prathama | .madhyama => .madhyama | .uttama => .uttama,
    match t.num with | .sg => .sg | .du => .du | .pl => .pl⟩

def hasTas (f : RootFormation.Frame) :=
  RootFormation.run RootFormation.future ⟨f,RootFormation.between f .tasi⟩

theorem hasTas_iff (f : RootFormation.Frame) :
    hasTas f = true ↔ RootFormation.Verbal f ∧ f.ending = .lut := by
  simp [hasTas,RootFormation.exactFuture.iff_spec,RootFormation.futureSpec,RootFormation.between]

def rau : Form := [.p .r,.p .au]
def ras : Form := [.p .r,.p .a,.p .s]
def se : Form := [.p .s,.p .e]
def e : Form := [.p .e]

def endings (t : RootChanges.Tin) : List Form :=
  (if RootChanges.futureEdit ⟨.lut,t,.rau⟩ then [rau] else []) ++
  (if RootChanges.futureEdit ⟨.lut,t,.ras⟩ then [ras] else []) ++
  (if AgreementEndings.middleRun .ti ⟨cell t,"e"⟩ then [e] else []) ++
  (if AgreementEndings.middleRun .thas ⟨cell t,"se"⟩ then [se] else [])

def Ending (t : RootChanges.Tin) (r : Form) :=
  (t.person = .prathama ∧ t.num = .du ∧ r = rau) ∨
  (t.person = .prathama ∧ t.num = .pl ∧ r = ras) ∨
  (t = ⟨.atmane,.uttama,.sg⟩ ∧ r = e) ∨
  (t = ⟨.atmane,.madhyama,.sg⟩ ∧ r = se)

private theorem singletonIf {α : Type} (x y : α) (b : Bool) :
    x ∈ (if b then [y] else []) ↔ b = true ∧ x = y := by cases b <;> simp

theorem endings_iff (t : RootChanges.Tin) (r : Form) :
    r ∈ endings t ↔ Ending t r := by
  simp only [endings,List.mem_append,singletonIf,RootChanges.exactLut.iff_spec,
    AgreementEndings.exactTi.iff_spec,AgreementEndings.exactThas.iff_spec]
  have bareE (v n) :
      "e" = AgreementEndings.spell ((B062.ting .atma v n).front ++ [.e]) ↔
        v = .uttama ∧ n = .sg := by cases v <;> cases n <;> decide
  rcases t with ⟨p,v,n⟩
  cases p <;> cases v <;> cases n <;>
    simp [Ending,cell,RootChanges.futureSpec,AgreementEndings.middleSpec,AgreementEndings.Tit,bareE]

def boundary (origin : Origin) (left right out : Form) : Junction :=
  {stem := left ++ [.p .s],origin,right,out}

def sContact (o : Origin) (l r : Form) :=
  let stem := (boundary o l r []).stem
  let zero := boundary o l r (stem.dropLast ++ r)
  let aspirated := boundary o l r (stem.dropLast ++ (.p .h :: r))
  if omitS .s zero || omitS .r zero then zero.out
  else if aspirate aspirated then aspirated.out else stem ++ r

open Classical in
theorem sContact_eq (o : Origin) (l r : Form) (h : o = .tasi ∨ o = .asBhu) :
    sContact o l r = if ((∃ t, r = .p .s :: t) ∨ (∃ t, r = .p .r :: t)) then
      l ++ r
    else if r = [.p .e] then l ++ [.p .h] ++ r
    else l ++ [.p .s] ++ r := by
  have rep (x : Form) :
      Replaces (boundary o l r ((boundary o l r []).stem.dropLast ++ (x ++ r))) (.p .s) x :=
    ⟨.inr rfl,l,by simp [boundary],by simp [boundary]⟩
  have zero : Replaces (boundary o l r ((boundary o l r []).stem.dropLast ++ r)) (.p .s) [] :=
    rep []
  have hh : Replaces (boundary o l r ((boundary o l r []).stem.dropLast ++ (.p .h :: r)))
      (.p .s) [.p .h] := rep [.p .h]
  simp only [sContact,Bool.or_eq_true,exactOmitS.iff_spec,exactOmitR.iff_spec,exactH.iff_spec,
    OmitSpec,AspirateSpec,zero,hh,FutureOrBe]
  simp [boundary,h]

def contact (l : Form) := sContact .tasi (l ++ [.p .t,.aa])

def futureWords (i : Future) :=
  if hasTas i.frame then (endings i.tin).map (contact i.left) else []

def FutureWord (i : Future) (w : Form) :=
  RootFormation.Verbal i.frame ∧ i.frame.ending = .lut ∧
    ∃ r, Ending i.tin r ∧
      w = i.left ++ [.p .t,.aa] ++ (if r = e then [.p .h,.p .e] else r)

theorem contact_eq (t : RootChanges.Tin) (l r : Form) (h : Ending t r) :
    contact l r = l ++ [.p .t,.aa] ++ (if r = e then [.p .h,.p .e] else r) := by
  rw [contact,sContact_eq _ _ _ (.inl rfl)]
  rcases h with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [se,rau,ras,e]

-- connects: Panini.Certified.RootChanges | Panini.Certified.RepeatedBase | future_iff | The third dual and plural supply r from their luṭ replacements, while the entire ending e gives h where se gives deletion.
theorem future_iff (i : Future) (w : Form) : w ∈ futureWords i ↔ FutureWord i w := by
  unfold futureWords
  split
  · next h =>
    obtain ⟨a,b⟩ := (hasTas_iff _).mp h
    simp only [FutureWord,a,b,true_and,List.mem_map,endings_iff]
    exact exists_congr fun r => and_congr_right fun hr =>
      (contact_eq _ _ _ hr ▸ eq_comm)
  · next h =>
    have no := mt (hasTas_iff _).mpr h
    rw [FutureWord,← and_assoc]
    simp only [List.not_mem_nil,no,false_and]

private def kar (t : RootChanges.Tin) : Future :=
  ⟨⟨⟨"kṛ",[]⟩,true,.lut⟩,[.p .k,.p .a,.p .r],t⟩

example : futureWords (kar ⟨.parasmai,.prathama,.du⟩) =
      [[.p .k,.p .a,.p .r,.p .t,.aa,.p .r,.p .au]] ∧
    futureWords (kar ⟨.atmane,.prathama,.pl⟩) =
      [[.p .k,.p .a,.p .r,.p .t,.aa,.p .r,.p .a,.p .s]] ∧
    futureWords (kar ⟨.atmane,.uttama,.sg⟩) = [[.p .k,.p .a,.p .r,.p .t,.aa,.p .h,.p .e]] ∧
    futureWords (kar ⟨.atmane,.madhyama,.sg⟩) = [[.p .k,.p .a,.p .r,.p .t,.aa,.p .s,.p .e]] ∧
    futureWords (kar ⟨.parasmai,.uttama,.sg⟩) = [] := ⟨rfl,rfl,rfl,rfl,rfl⟩

example : let t : RootChanges.Tin := ⟨.parasmai,.prathama,.du⟩
    futureWords {kar t with frame := {(kar t).frame with ending := .lrt}} = [] ∧
    futureWords {kar t with frame := {(kar t).frame with independentRoot := false}} = [] :=
  ⟨rfl,rfl⟩

def slp (xs : Form) := (Grammar.Phonemes.slp (xs.map Grammar.Phonemes.from126)).toList

/-! ## The same s junction after as

Use the root of being with a direct sārvadhātuka, the actual suffix
sounds and the list of its indicators. Assume the ṅit behaviour from
1.2.4 is the only possible source of k or ṅ marking at this site.
As in StemElisions at 6.4.111, the root can first lose a. Its s is
still the root's s for the next operation. Report only these changes,
before any other prescription. The marker and pada analysis is
supplied, including where the middle is licensed.
-/

def confer (marks : List Sound) (r : Form) : Retention.Request :=
  {left := [some ⟨.other,.a,[.s],.other⟩],suffix := .other,
   front := ((r.head?.map fun p => Retention.Initial.ordinary p.radical).getD .absent),
   markers := marks,classes := [.sarvadhatuka],result := .asNg}

def inside (marks : List Sound) (r : Form) : StemElisions.AInside :=
  ⟨[],.asBe,['a','s'],[],
    {series := .sarva,sounds := slp r,
     marks := if Retention.fromClass (confer marks r) then ['N'] else []},['s']⟩

theorem inside_iff (marks : List Sound) (r : Form) :
    StemElisions.aInside (inside marks r) = true ↔ .p ∉ marks := by
  have grant : Retention.fromClass (confer marks r) = true ↔ .p ∉ marks := by
    rw [Retention.exactClass.iff_spec]
    have no : (∀ letter ∈ marks, letter ≠ Sound.p) ↔ .p ∉ marks :=
      ⟨fun h h' => h _ h' rfl,fun h _ h' e' => h (e' ▸ h')⟩
    simp [Retention.classSpec,confer,no]
  rw [StemElisions.exactAInside.iff_spec]
  simp only [StemElisions.AInsideChange,StemElisions.Weak,StemElisions.Marked,inside,grant]
  by_cases h : Sound.p ∈ marks <;> simp [h]

def being (marks : List Sound) (r : Form) :=
  let a := if StemElisions.aInside (inside marks r) then [] else [Phone.p .a]
  sContact .asBhu a r

open Classical in
-- connects: Panini.Certified.StemElisions | Panini.Certified.RepeatedBase | being_eq | The s of as remains available for deletion or h after the independent ṅit loss of a.
theorem being_eq (marks : List Sound) (r : Form) :
    being marks r = (if Sound.p ∈ marks then [.p .a] else []) ++
      (if ((∃ t, r = .p .s :: t) ∨ ∃ t, r = .p .r :: t) then r
       else if r = [.p .e] then [.p .h,.p .e] else .p .s :: r) := by
  rw [being,sContact_eq _ _ _ (.inr rfl)]
  simp only [inside_iff]
  by_cases h : Sound.p ∈ marks <;> simp [h] <;> split <;> simp_all <;> split <;> rfl

example : being [.p] [.p .s,.p .i] = [.p .a,.p .s,.p .i] ∧
    being [.«ṭ»] [.p .e] = [.p .h,.p .e] ∧
    being [] [.p .e,.p .t] = [.p .s,.p .e,.p .t] := ⟨rfl,rfl,rfl⟩

/-! ## The long ī of dīdhīṅ and vevīṅ

Use a final ī in a verbal aṅga, with an effective sārvadhātuka or
ārdhadhātuka and its independently settled markers. No other special
grade, replacement or sandhi is in scope. 7.3.84 makes an ordinary
guṇa proposal. The origin test of 1.1.6 can protect this particular
vowel, leaving it available to 7.4.53. Protection itself never licenses
loss, and the right sounds are read after any iṭ insertion.
See the readings of GradeLocus on 1.1.6 and RepeatedBase on 7.4.53.
-/

inductive Lexeme where
  | didhi | vevi | regular
  deriving DecidableEq

def Lexeme.source : Lexeme → B001.Source
  | .didhi => .didhi | .vevi => .vevi | .regular => .regular

def Lexeme.origin : Lexeme → Origin
  | .didhi => .didhi | .vevi => .vevi | .regular => .other

structure LongI where
  lex : Lexeme
  before : Form
  suffix : Form
  ardha : Bool
  marks : List VerbAlternation.Mark := []

def offer (i : LongI) : VerbAlternation.Site :=
  {left := slp i.before,trial := 'I',right := [],
   a := {cls := if i.ardha then .ardha else .sarva,text := slp i.suffix,marks := i.marks},
   out := slp i.before ++ ['e']}

def obstacle (i : LongI) : GradeLocus.Query :=
  let pos : GradeLocus.Position := ⟨i.before.length, .i, i.lex.source⟩
  ⟨{target := ⟨⟨.grade .guna,false,[pos]⟩,pos,.guna⟩,
    trigger := 0,ardha := i.ardha,events := []},.block⟩

def Protected (i : LongI) := i.lex = .didhi ∨ i.lex = .vevi

theorem obstacle_iff (i : LongI) :
    GradeLocus.issue GradeLocus.protectedOrigin (obstacle i) = true ↔ Protected i := by
  rw [GradeLocus.exactOrigin.iff_spec]
  cases h : i.lex <;> simp [GradeLocus.originSpec,GradeLocus.licensed,obstacle,
    Lexeme.source,Protected,h]

theorem offer_iff (i : LongI) :
    VerbAlternation.regularRun (offer i) = true ↔ VerbAlternation.Free (offer i).a := by
  rw [VerbAlternation.exactRegular.iff_spec,VerbAlternation.Regular]
  exact and_iff_left ⟨rfl,['e'],.inl ⟨.inr rfl,rfl⟩,rfl⟩

def strong (i : LongI) :=
  VerbAlternation.regularRun (offer i) &&
    !GradeLocus.issue GradeLocus.protectedOrigin (obstacle i)

def Strong (i : LongI) := VerbAlternation.Free (offer i).a ∧ ¬ Protected i

theorem strong_iff (i : LongI) : strong i = true ↔ Strong i := by
  simp only [strong,Strong,Bool.and_eq_true,offer_iff,Bool.not_eq_true',
    Bool.eq_false_iff,Ne,obstacle_iff]

def edge (i : LongI) : Junction :=
  {stem := i.before ++ [if strong i then .p .e else .ii],origin := i.lex.origin,right := i.suffix,
   category := if i.ardha then .ardhadhatuka else .otherSuffix,out := i.before ++ i.suffix}

def Onset (xs : Form) :=
  ∃ x ∈ [Phone.p .y,.p .i,.ii], ∃ t, xs = x :: t

theorem loss_iff (i : LongI) : longILoss (edge i) = true ↔ Protected i ∧ Onset i.suffix := by
  have roots : (i.lex.origin = .didhi ∨ i.lex.origin = .vevi) ↔ Protected i := by
    cases h : i.lex <;> simp [Protected,h,Lexeme.origin]
  rw [exactLongI.iff_spec,LongILossSpec]
  change (i.lex.origin = .didhi ∨ i.lex.origin = .vevi) ∧
    Onset i.suffix ∧ Replaces (edge i) .ii [] ↔ _
  rw [roots]
  refine and_congr_right fun h => and_iff_left ?_
  have no : strong i ≠ true := fun k => ((strong_iff _).mp k).2 h
  exact ⟨by cases a : i.ardha <;> simp [edge,a],i.before,by simp [edge,no],rfl⟩

def longWord (i : LongI) :=
  if longILoss (edge i) then (edge i).out else (edge i).stem ++ i.suffix

def LongWord (i : LongI) (w : Form) :=
  (Protected i ∧ Onset i.suffix ∧ w = i.before ++ i.suffix) ∨
  (Strong i ∧ w = i.before ++ [.p .e] ++ i.suffix) ∨
  (¬ Strong i ∧ ¬ (Protected i ∧ Onset i.suffix) ∧ w = i.before ++ [.ii] ++ i.suffix)

-- connects: Panini.Certified.GradeLocus | Panini.Certified.RepeatedBase | longWord_iff | An origin veto on an actual guṇa offer keeps ī available for deletion only with the required suffix onset.
theorem longWord_iff (i : LongI) (w : Form) : w = longWord i ↔ LongWord i w := by
  classical
  simp only [longWord,loss_iff,LongWord]
  simp only [edge,strong_iff]
  by_cases h : Strong i
  · simp [h,h.2]
  · by_cases k : Protected i <;> by_cases o : Onset i.suffix <;> simp [h,k,o]

private def shine : LongI := ⟨.didhi,[.p .d,.ii,.p .dh],[.p .y,.p .a],true,[]⟩

example : VerbAlternation.regularRun (offer shine) = true ∧
    longWord shine = [.p .d,.ii,.p .dh,.p .y,.p .a] ∧
    longWord {shine with lex := .regular} = [.p .d,.ii,.p .dh,.p .e,.p .y,.p .a] ∧
    longWord {shine with suffix := [.p .t,.p .i]} = [.p .d,.ii,.p .dh,.ii,.p .t,.p .i] ∧
    longWord ⟨.vevi,[.p .v,.p .e,.p .v],[.p .i,.p .t,.p .a],true,[.k]⟩ =
      [.p .v,.p .e,.p .v,.p .i,.p .t,.p .a] := ⟨rfl,rfl,rfl,rfl,rfl⟩

/-! ## The short u newly visible in car and phal

Follow the local car and both phal readings of
[87–89](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.89.htm).
Use the unaltered liquid of the supplied root at the contact check.
Only the radical and effective suffix are returned. Any earlier copy
is outside this interval. The r in cur can now condition
[8.2.77](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.77.htm).
This is a verbal, non-bha contact and neither cur nor phul is kur
or chur. We do not model independent changes to the liquid, the
suffix consonant, or their order. Silence means no contribution
from this pair of root-vowel rules.
-/

inductive Radical where
  | walk | split | yieldFruit
  deriving DecidableEq

def Radical.key : Radical → String
  | .walk => "car" | .split => "ñiphalā" | .yieldFruit => "phal"

def Radical.start : Radical → Sound
  | .walk => .c | _ => .ph

def Radical.stop : Radical → Sound
  | .walk => .r | _ => .l

structure Contact where
  root : Radical
  place : Place
  trigger : Trigger
  suffix : Option Form

def uSite (x : Contact) : RootSite :=
  {root := x.root.key,trigger := x.trigger,place := x.place,
   beforeVowel := [.p x.root.start],atVowel := .p .a,afterVowel := [.p x.root.stop],
   suffix := x.suffix,out := [.p x.root.start,.p .u,.p x.root.stop]}

def Grant (x : Contact) :=
  (Intensive x.trigger ∧ x.place = .rootAfterCopy) ∨
  ((x.place = .simpleRoot ∨ x.place = .rootAfterCopy) ∧ ∃ t, x.suffix = some (.p .t :: t))

theorem grant_iff (x : Contact) :
    (intensiveU (uSite x) || tSuffix (uSite x)) = true ↔ Grant x := by
  have valid : NewU (uSite x) := by
    refine ⟨?_,rfl,rfl⟩
    cases h : x.root <;> simp [CarPhal,uSite,h,Radical.key]
  simp only [Bool.or_eq_true,exactIntensiveU.iff_spec,exactTSuffix.iff_spec,
    IntensiveUSpec,TSuffixSpec,valid,and_true]
  rfl

def lengthSite (x : Contact) : ConsonantChoice.LengthSite :=
  let q := uSite x
  {earlier := q.beforeVowel.map Phone.radical,focus := .u,
   remaining := q.afterVowel.map Phone.radical,
   right := (q.suffix.getD []).map Phone.radical,out := .uu}

def LongContact (x : Contact) :=
  x.root = .walk ∧ ∃ p ps, x.suffix = some (p :: ps) ∧ ConsonantChoice.Hal p.radical

theorem length_iff (x : Contact) :
    ConsonantChoice.longContact (lengthSite x) = true ↔ LongContact x := by
  rw [ConsonantChoice.exactLongContact.iff_spec]
  have vowels : ConsonantChoice.Longer (lengthSite x).focus (lengthSite x).out :=
    .inr (.inl ⟨.inl rfl,rfl⟩)
  have rv : ConsonantChoice.AtRV (lengthSite x) ↔ x.root = .walk := by
    cases h : x.root <;> simp [ConsonantChoice.AtRV,lengthSite,uSite,h,Radical.stop,Phone.radical]
  rw [ConsonantChoice.LongContactSpec,and_iff_left vowels,ConsonantChoice.ContactLength,rv]
  apply and_congr_right
  intro _
  cases h : x.suffix with
  | none => simp [lengthSite,uSite,h]
  | some xs => cases xs <;> simp [lengthSite,uSite,h]

def contactWord (x : Contact) : Option Form :=
  let q := uSite x
  if intensiveU q || tSuffix q then
    let radical := if ConsonantChoice.longContact (lengthSite x) then
        q.out.set 1 .uu else q.out
    some (radical ++ q.suffix.getD [])
  else none

def ContactWord (x : Contact) (w : Form) :=
  Grant x ∧ ∃ v, ((LongContact x ∧ v = Phone.uu) ∨ (¬LongContact x ∧ v = .p .u)) ∧
    w = [.p x.root.start,v,.p x.root.stop] ++ x.suffix.getD []

-- connects: Panini.Certified.RepeatedBase | Panini.Certified.ConsonantChoice | contactWord_iff | Either an intensive or a t-initial suffix introduces u. Only a following consonant at the r-final radical then lengthens it.
theorem contactWord_iff (x : Contact) (w : Form) :
    contactWord x = some w ↔ ContactWord x w := by
  classical
  simp only [contactWord,grant_iff,length_iff,ContactWord]
  by_cases g : Grant x
  · by_cases l : LongContact x <;> simp [g,l,uSite,eq_comm (a := w)]
  · simp [g]

private def walk : Contact := ⟨.walk,.simpleRoot,.otherSuffix,some [.p .t,.p .i]⟩

example : contactWord walk = some [.p .c,.uu,.p .r,.p .t,.p .i] ∧
    contactWord {walk with root := .split} = some [.p .ph,.p .u,.p .l,.p .t,.p .i] ∧
    contactWord {walk with place := .inCopy} = none ∧
    contactWord {walk with suffix := some [.p .i,.p .t,.p .i]} = none ∧
    contactWord {walk with trigger := .yan,place := .rootAfterCopy,suffix := some [.p .y,.p .a]} =
      some [.p .c,.uu,.p .r,.p .y,.p .a] := ⟨rfl,rfl,rfl,rfl,rfl⟩

example : let q := uSite {walk with trigger := .yanLuk,place := .rootAfterCopy}
    intensiveU q = true ∧ tSuffix q = true := ⟨rfl,rfl⟩

/-! ## Recovering the history of a Vedic citation from its affix

Read the eighteen irregular words as in RootDoubling, following
[the enumerative reading of 7.4.65](https://sanskritvidya.com/panini/7/4/65).
An observed citation can have more than one lexical and derivational
history. Recover all of them under a separately given agreement slot or
a śatṛ analysis. We select against the *technical* endings, retaining
ṭit middle and imperative changes and both ṇal slots. The three cited
inflections of participles check jas, ṅas and am, not just a visible
final letter. Bare participle citations do not license arbitrary
inflections in this inventory.

For iyarti, the independently supplied material after al is understood
to belong to the given laṭ analysis. Likewise the preverb of syand is
supplied in its effective spelling. This is an inverse lookup for exact
unaccented citation spellings. It makes no selection of these contexts
and does not extend the list by analogy.
-/

namespace Verse

open Certified.RootDoubling (Citation Shape Redup Reading Named)
open Certified.AgreementEndings (Cell test assign assignment middleRun middleSpec
  perfect perfectSpec editRun editSpec)

inductive Demand where
  | finite (slot : Cell)
  | stem
  | inflected (c : B063.Case) (n : B063.Count)

def finite (c : Cell) (s : Shape) :=
  (s == .latTip && c.mode == .lat && test assign ⟨c,"tip"⟩) ||
  (s == .latSip && c.mode == .lat && test assign ⟨c,"sip"⟩) ||
  (s == .lotTu && editRun .toU ⟨c,[.t,.u]⟩) ||
  (s == .latTa && c.mode == .lat && test assign ⟨c,"ta"⟩ && middleRun .ti ⟨c,"te"⟩) ||
  (s == .lat && c.mode == .lat) ||
  (s == .lungTip && c.mode == .lung && test assign ⟨c,"tip"⟩) ||
  (s == .litNal && test perfect ⟨c,"ṇal"⟩)

def Finite (c : Cell) (s : Shape) :=
  (s = .latTip ∧ c.mode = .lat ∧ assignment ⟨c,"tip"⟩) ∨
  (s = .latSip ∧ c.mode = .lat ∧ assignment ⟨c,"sip"⟩) ∨
  (s = .lotTu ∧ editSpec .toU ⟨c,[.t,.u]⟩) ∨
  (s = .latTa ∧ c.mode = .lat ∧ assignment ⟨c,"ta"⟩ ∧ middleSpec .ti ⟨c,"te"⟩) ∨
  (s = .lat ∧ c.mode = .lat) ∨
  (s = .lungTip ∧ c.mode = .lung ∧ assignment ⟨c,"tip"⟩) ∨
  (s = .litNal ∧ perfectSpec ⟨c,"ṇal"⟩)

theorem finite_iff (c : Cell) (s : Shape) : finite c s = true ↔ Finite c s := by
  simp only [finite,Finite,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    AgreementEndings.exactTing.iff_spec,AgreementEndings.exactTi.iff_spec,
    AgreementEndings.exactPerfectActive.iff_spec,AgreementEndings.exactU.iff_spec,
    and_assoc,or_assoc]

def sup (c : B063.Case) (n : B063.Count) (stem name : String) :=
  Feminines.inflect ⟨.stem,stem,c,n,stem,name⟩

theorem sup_iff (c : B063.Case) (n : B063.Count) (stem name : String) :
    sup c n stem name = true ↔ name = B063.sup c n := by
  simp [sup,Feminines.exactSup.iff_spec,Feminines.isInflection,Feminines.Nominal]

def fits (d : Demand) (s : Shape) : Bool :=
  match d with
  | .finite c => finite c s
  | .stem => s == .satr
  | .inflected c n =>
      (s == .satrJas && sup c n "davidhvat" "jas") ||
      (s == .satrNgas && sup c n "taritrat" "ṅas") ||
      (s == .satrAm && sup c n "sarīsṛpat" "am")

def Fits (d : Demand) (s : Shape) : Prop :=
  match d with
  | .finite c => Finite c s
  | .stem => s = .satr
  | .inflected c n =>
      (s = .satrJas ∧ c = .nom ∧ n = .pl) ∨
      (s = .satrNgas ∧ c = .gen ∧ n = .sg) ∨
      (s = .satrAm ∧ c = .acc ∧ n = .sg)

theorem fits_iff (d : Demand) (s : Shape) : fits d s = true ↔ Fits d s := by
  cases d with
  | finite c => exact finite_iff c s
  | stem => exact beq_iff_eq
  | inflected c n =>
    have jas : "jas" = B063.sup c n ↔ c = .nom ∧ n = .pl := by
      cases c <;> cases n <;> decide
    have ngas : "ṅas" = B063.sup c n ↔ c = .gen ∧ n = .sg := by
      cases c <;> cases n <;> decide
    have am : "am" = B063.sup c n ↔ c = .acc ∧ n = .sg := by
      cases c <;> cases n <;> decide
    simp only [fits,Fits,Bool.or_eq_true,Bool.and_eq_true,sup_iff,beq_iff_eq,jas,ngas,am,or_assoc]

structure Context where
  vedic : Bool
  demand : Demand
  preverb : String := ""
  latAfterCopy : String := ""

abbrev Key := RootDoubling.Entry

def lexicon : List Key :=
  [.dhrng,.dharayati,.bhu,.tij,.iyarti,.phan,.syand,.kr,.krand,.bhr,
   .dhvr,.dyut,.tarati,.srp,.vrj,.mrj,.gam]

def reading (i : Context) (k : Key) (c : Citation) : Reading :=
  ⟨i.vedic,k,c,i.preverb,i.latAfterCopy⟩

def examples (i : Context) (k : Key) :=
  RootDoubling.catalogue (reading i k ⟨.other,.other,""⟩)

theorem examples_iff (i : Context) (k : Key) (c : Citation) :
    c ∈ examples i k ↔ Named (reading i k c) := by
  rw [← RootDoubling.exactCitations.iff_spec,RootDoubling.named,List.contains_iff_mem]
  rfl

theorem support (i : Context) (k : Key) (c : Citation) (h : Named (reading i k c)) :
    k ∈ lexicon := by
  cases k <;> first | decide | simp [Named,reading] at h

def inventory (i : Context) :=
  lexicon.flatMap fun k =>
    ((examples i k).filter (fun c => fits i.demand c.slot)).map (k,·)

theorem inventory_iff (i : Context) (k : Key) (c : Citation) :
    (k,c) ∈ inventory i ↔ Named (reading i k c) ∧ Fits i.demand c.slot := by
  rw [inventory,List.mem_flatMap]
  constructor
  · rintro ⟨_,_,h⟩
    obtain ⟨_,p,eq⟩ := List.mem_map.mp h
    cases eq
    obtain ⟨a,b⟩ := List.mem_filter.mp p
    exact ⟨(examples_iff ..).mp a,(fits_iff ..).mp b⟩
  · rintro ⟨a,b⟩
    exact ⟨k,support _ _ _ a,List.mem_map.mpr ⟨c,
      List.mem_filter.mpr ⟨(examples_iff ..).mpr a,(fits_iff ..).mpr b⟩,rfl⟩⟩

def recover (i : Context) (w : String) :=
  ((inventory i).filter fun z => z.2.word == w).map fun z => (z.1,z.2.source)

def Analysis (i : Context) (w : String) (k : Key) (r : Redup) :=
  ∃ s, Named (reading i k ⟨r,s,w⟩) ∧ Fits i.demand s

-- connects: Panini.Certified.RootDoubling | Panini.Certified.AgreementEndings | recover_iff | Invert the Vedic catalogue under actual finite or participial slots while retaining the two ślu and yaṅ-luk histories for dhṛ.
theorem recover_iff (i : Context) (w : String) (k : Key) (r : Redup) :
    (k,r) ∈ recover i w ↔ Analysis i w k r := by
  rw [recover,List.mem_map]
  constructor
  · rintro ⟨⟨a,⟨x,s,t⟩⟩,h,p⟩
    cases p
    obtain ⟨h',e'⟩ := List.mem_filter.mp h
    have et : t = w := beq_iff_eq.mp e'
    subst t
    exact ⟨s,(inventory_iff ..).mp h'⟩
  · rintro ⟨s,h⟩
    exact ⟨(k,⟨r,s,w⟩),List.mem_filter.mpr ⟨(inventory_iff ..).mpr h,beq_iff_eq.mpr rfl⟩,rfl⟩

private def present : Context :=
  {vedic := true,demand := .finite ⟨.lat,.para,.prathama,.sg⟩}

private def dhrReadings : List (Key × Redup) :=
  [(.dhrng,.slu),(.dhrng,.yanLuk),(.dharayati,.slu),(.dharayati,.yanLuk)]

example : recover present "dādharti" = dhrReadings ∧ recover present "dardharti" = dhrReadings ∧
    recover present "dardharṣi" = [] ∧
    recover {present with demand := .finite ⟨.lat,.para,.madhyama,.sg⟩} "dardharṣi" = dhrReadings ∧
    recover {present with vedic := false} "dādharti" = [] := ⟨rfl,rfl,rfl,rfl,rfl⟩

example : recover {present with demand := .finite ⟨.lotV,.para,.prathama,.sg⟩} "bobhūtu" =
      [(.bhu,.yanLuk)] ∧
    recover {present with demand := .finite ⟨.lat,.atma,.prathama,.sg⟩} "tetikte" =
      [(.tij,.yanLuk)] ∧
    recover {present with demand := .finite ⟨.lit,.para,.prathama,.sg⟩} "marmṛjya" =
      [(.mrj,.lit)] ∧
    recover {present with latAfterCopy := "arti"} "alarti" = [(.iyarti,.slu)] :=
  ⟨rfl,rfl,rfl,rfl⟩

example : recover {present with demand := .stem,preverb := "saṃ"} "saṃsaniṣyadat" =
      [(.syand,.yanLuk)] ∧
    recover {present with demand := .stem,preverb := "ā"} "saṃsaniṣyadat" = [] ∧
    recover {present with demand := .inflected .nom .pl} "davidhvataḥ" = [(.dhvr,.yanLuk)] ∧
    recover {present with demand := .inflected .gen .sg} "davidhvataḥ" = [] ∧
    recover {present with demand := .inflected .gen .sg} "taritrataḥ" = [(.tarati,.slu)] ∧
    recover {present with demand := .inflected .acc .sg} "sarīsṛpatam" = [(.srp,.slu)] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Verse

end Panini.Whole.RepeatedAffix
