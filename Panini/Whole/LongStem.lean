import Panini.Whole.Cases
import Panini.Certified.Augments
import Panini.Certified.PronounChanges
import Panini.Certified.NominalBases
import Panini.Certified.ClusterChanges

/-!
# From a dependent to a genitive plural in ṛṇām or ṝṇām

Scope: ordinary cardinal readings of the *dependent* under 2.3.50, without
competing upapada or kāraka prescriptions. The simple prātipadikas are
feminine tri and catur, nṛ, pitṛ and kartṛ. The count of a numeral is its
own cardinality. A left context may precede the operand. It cannot be part
of the aṅga. The prescribed suP must survive, and the result is the single
unaccented pada, before external sandhi. No compound, unrestricted Vedic
substitution, verse attestation or other declension is claimed.

Kāśikā at 6.4.4 expressly uses the prohibition to establish priority of
nuṭ over 7.2.100. Test the latter on actual post-augment sounds. At 6.4.6
follow Nyāsa's reading admitting both quantities outside chandas as well.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.99.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.100.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.54.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.6.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.1.htm
-/

namespace Panini.Whole.LongStem
open Batch Certified
open PronounChanges (Gender)
open B163 (Phone Stem)

inductive Entry where
  | tri (g : Gender) | catur (g : Gender) | nr | pitr | kartr

inductive Base where
  | tisr | catasr | nr | pitr | kartr
  deriving DecidableEq

def Entry.key : Entry → String
  | .tri _ => "tri" | .catur _ => "catur"
  | .nr => "nṛ" | .pitr => "pitṛ" | .kartr => "kartṛ"

def Entry.base : Entry → Base
  | .tri _ => .tisr | .catur _ => .catasr
  | .nr => .nr | .pitr => .pitr | .kartr => .kartr

/-- All segments to the left of the final vowel are identical in IAST
and SLP1 for this lexicon. -/
def Base.left : Base → List Char
  | .tisr => ['t','i','s'] | .catasr => ['c','a','t','a','s']
  | .nr => ['n'] | .pitr => ['p','i','t'] | .kartr => ['k','a','r','t']

def Base.sounds (b : Base) : Stem :=
  let pre : List Sound := match b with
    | .tisr => [.t,.i,.s] | .catasr => [.c,.a,.t,.a,.s]
    | .nr => [.n] | .pitr => [.p,.i,.t] | .kartr => [.k,.a,.r,.t]
  pre.map Phone.listed ++ [.listed .«ṛ»]

abbrev Graph := CaseAssignment.Graph (CaseOptions.Dependency Nat)

structure Input where
  entry : Entry
  count : Nat
  dep : Graph
  vedic : Bool := false
  before : List Bases.Part := []
  start : Nat := 0
  elided : Bool := false

def Appropriate : Entry → Nat → Prop
  | .tri g, k => g = .feminine ∧ k = 3
  | .catur g, k => g = .feminine ∧ k = 4
  | _, _ => True

def Domain (i : Input) :=
  CaseAssignment.Related i.dep CaseOptions.Relational ∧ 3 ≤ i.count ∧
  Appropriate i.entry i.count ∧ i.start = i.before.length ∧ i.elided = false

inductive Ending where | bare | nam
  deriving DecidableEq

def Ending.phones : Ending → Stem
  | .bare => [.aa,.listed .m]
  | .nam => [.listed .n,.aa,.listed .m]

def boundary (e : Ending) : PronounChanges.Boundary :=
  ⟨.sup .gen .pl,e.phones.map Phone.base,false⟩

def replace (n : PronounChanges.Nominal) (g : Gender) (b : Base) :=
  PronounChanges.feminine ⟨[],⟨n,g,g⟩,boundary .bare,b.left ++ ['ṛ']⟩

def matchesEntry (x : Entry) (k : Nat) :=
  match x with
  | .tri g => replace .tri g x.base && k == 3
  | .catur g => replace .catur g x.base && k == 4
  | _ => true

theorem matches_iff (x : Entry) (k : Nat) :
    matchesEntry x k = true ↔ Appropriate x k := by
  have v : PronounChanges.Vibhakti (boundary .bare).kind := .inl ⟨_,_,rfl⟩
  have t : Base.tisr.left ++ ['ṛ'] = "tisṛ".toList := by decide
  have c : Base.catasr.left ++ ['ṛ'] = "catasṛ".toList := by decide
  cases x <;> simp [matchesEntry,replace,PronounChanges.exactFeminine.iff_spec,
    PronounChanges.feminineSpec,PronounChanges.Result,v,Entry.base,t,c,Appropriate]

def idx := Nominal.cellIndex .gen .pl
def citation := Nominal.notationOf (Nominal.recorded .gen .pl)

def operand (i : Input) : Bases.Span :=
  let base := [Bases.Part.material i.entry.key]
  ⟨i.before ++ base,.prescription (.sup idx) i.start i.elided,base⟩

theorem operand_iff (i : Input) :
    Bases.namesAnga (operand i) = true ↔ i.start = i.before.length ∧ i.elided = false := by
  simp [Bases.exactAnga.iff_spec,Bases.angaSpec,operand]

/-- The four length instructions inherit the aṅga condition. Check its
actual operand against the start of this very suP prescription. -/
def inScope (i : Input) :=
  [3,4,5,6].all (fun j => NominalBases.anga ⟨⟨j,[],[.anga]⟩,6,4⟩) &&
    Bases.namesAnga (operand i)

theorem scope_iff (i : Input) :
    inScope i = true ↔ i.start = i.before.length ∧ i.elided = false := by
  simp [inScope,List.all_eq_true,NominalBases.exactAnga.iff_spec,
    NominalBases.Anga,operand_iff]

def issue (i : Input) :=
  CaseOptions.residue (Cases.canonical i.dep .pl .gen) &&
  Nominal.acceptsNumber .gen i.count .pl &&
  Feminines.inflect ⟨.stem,i.entry.key,.gen,.pl,i.entry.key,citation⟩ &&
  matchesEntry i.entry i.count && inScope i

theorem issue_iff (i : Input) : issue i = true ↔ Domain i := by
  simp [issue,CaseOptions.exactResidue.iff_spec,CaseOptions.residueSpec,
    Nominal.number_iff,Nominal.Numbered,Feminines.exactSup.iff_spec,
    Feminines.isInflection,Feminines.Nominal,citation,(Nominal.recitations .gen .pl).2.1,
    matches_iff,scope_iff,Domain,and_assoc,
    show (Cases.canonical i.dep .pl .gen).input = i.dep from rfl]

/-- Test the augment on the *replaced* stem. The slot is morphological,
so an ām from another source cannot take this route. -/
def augment (b : Base) (s : Option (B161.Case × B161.Count)) : Ending :=
  if Augments.basicRun {slot := s, body := b.sounds, result := Ending.nam.phones}
  then .nam else .bare

theorem augment_iff (b : Base) (s : Option (B161.Case × B161.Count)) :
    augment b s = .nam ↔ s = some (.gen,.pl) := by
  have short : Augments.Hrasva b.sounds := by
    cases b <;> exact ⟨_,.«ṛ»,rfl,by decide⟩
  simp [augment,Augments.exactBasicNut.iff_spec,Augments.BasicNut,Augments.GenPl,
    short,Ending.phones]

structure Contact where
  b : Base
  vedic : Bool
  ending : Ending
  deriving DecidableEq

abbrev Ticket := Fin 21 × String

/-- Decode the original occurrence before exporting it to the augment
checker. At this interface any other cell lies outside the ām branch. -/
def slot (t : Ticket) : Option (B161.Case × B161.Count) :=
  if t.1 == idx && (B063.readSup t.2).contains (.gen,.pl) then some (.gen,.pl)
  else none

-- connects: Panini.Whole.Attachment | Panini.Certified.Augments | suffix_iff | The recitation index and inverse reading of the emitted technical citation must agree before nuṭ can be inserted.
theorem suffix_iff (b : Base) (t : Ticket) :
    augment b (slot t) = .nam ↔ t = (17,"ām") := by
  obtain ⟨j,z⟩ := t
  have am : B063.sup .gen .pl = "ām" := by decide
  have pos : idx = 17 := by decide
  simp [augment_iff,slot,B063.readSupIff,am,pos,eq_comm (a := "ām")]

def attach (i : Input) : List (Ticket × Contact) :=
  let t := (idx,citation)
  if issue i then [(t,⟨i.entry.base,i.vedic,augment i.entry.base (slot t)⟩)]
  else []

def Attached (i : Input) (t : Ticket) (c : Contact) :=
  Domain i ∧ t = (17,"ām") ∧ c = ⟨i.entry.base,i.vedic,.nam⟩

-- connects: Panini.Certified.PronounChanges | Panini.Certified.Augments | attach_iff | Feminine replacement makes even catur a short vowel stem for nuṭ on the licensed genitive plural.
theorem attach_iff (i : Input) (t : Ticket) (c : Contact) :
    (t,c) ∈ attach i ↔ Attached i t c := by
  have id : idx = 17 := by decide
  have am : citation = "ām" := by decide
  have a := (suffix_iff i.entry.base (17,"ām")).mpr rfl
  simp only [attach,id,am,a]
  split <;> simp_all [Attached,← issue_iff]

def first : Pass Input Ticket Contact where
  accepts := Domain
  allows := Attached
  run := attach
  checked := attach_iff
  progress i := by simp [Attached]

def numeral (b : Base) := b = .tisr ∨ b = .catasr

def competingR (b : Base) (e : Ending) :=
  let n := match b with
    | .tisr => PronounChanges.Nominal.tisr
    | .catasr => .catasr
    | _ => .other
  PronounChanges.numeralR ⟨[],⟨n,.feminine,.feminine⟩,boundary e,b.left ++ ['r']⟩

theorem competes_iff (b : Base) (e : Ending) :
    competingR b e = true ↔ numeral b ∧ e = .bare := by
  have v : PronounChanges.Vibhakti (boundary e).kind := .inl ⟨_,_,rfl⟩
  have h : PronounChanges.Vowel (boundary e) ↔ e = .bare := by
    cases e <;> simp [PronounChanges.Vowel,boundary,Ending.phones,Phone.base,
      PronounChanges.vowels]
  have t : Base.tisr.left ++ ['r'] = "tisr".toList := by decide
  have c : Base.catasr.left ++ ['r'] = "catasr".toList := by decide
  cases b <;> simp [competingR,PronounChanges.exactNumeralR.iff_spec,
    PronounChanges.numeralRSpec,PronounChanges.Result,v,h,t,c,numeral]

-- connects: Panini.Certified.Augments | Panini.Certified.PronounChanges | preemption | The competitor active against bare ām loses its vowel trigger on the very same genitive after nuṭ.
theorem preemption (b : Base) (hn : numeral b) :
    competingR b .bare = true ∧
    competingR b (augment b (some (.gen,.pl))) = false := by
  simp [← Bool.not_eq_true,competes_iff,hn,(augment_iff b _).mpr rfl]

def site (c : Contact) (long : Bool) : StemLength.Nominal :=
  ⟨⟨c.b.left,'f',[],c.b.left ++ [if long then 'F' else 'f']⟩,
    match c.ending with | .nam => .nam | .bare => .bareAm, c.vedic⟩

/-- The negative rule removes a long candidate even though it blesses
only the *short* candidate. A veto checked on the long proposal alone
would fail. Alternatives are filtered once per quantity. -/
def lengthOK (c : Contact) (long : Bool) :=
  let q := site c long
  (StemLength.namRun q && !StemLength.numeralRun (site c false)) ||
    StemLength.numeralRun q || StemLength.vedicRun q || StemLength.nrRun q

def Quantity (b : Base) (vedic long : Bool) : Prop :=
  match b with
  | .tisr | .catasr => long = false ∨ vedic = true
  | .nr => True
  | .pitr | .kartr => long = true

theorem length_iff (c : Contact) (long : Bool) :
    lengthOK c long = true ↔ c.ending = .nam ∧ Quantity c.b c.vedic long := by
  simp only [lengthOK,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,StemLength.exactNam.iff_spec,StemLength.exactNoLong.iff_spec,
    StemLength.exactVedic.iff_spec,StemLength.exactNr.iff_spec]
  obtain ⟨b,v,e⟩ := c
  cases b <;> cases e <;> cases long <;>
    simp [StemLength.Nam,StemLength.NoLong,StemLength.VedicNumerals,StemLength.Numerals,
      StemLength.Nr,StemLength.Lengthened,StemLength.Length,site,Base.left,Quantity]

def source (long : Bool) : ClusterChanges.Letter :=
  if long then .plain .rr else ClusterChanges.lit .«ṛ»

def join (e : Ending) (long : Bool) : ClusterChanges.Local :=
  let onset := (e.phones.headD .aa).base
  ⟨{ src := source long, target := ClusterChanges.lit onset,
     out := [source long,ClusterChanges.lit .«ṇ»] },0,0⟩

theorem join_iff (e : Ending) (long : Bool) :
    ClusterChanges.adjacent (join e long) = true ↔ e = .nam := by
  rw [ClusterChanges.exactAdjacent.iff_spec]
  unfold ClusterChanges.AdjacentSpec ClusterChanges.Cause
  cases e <;> cases long <;> decide

def legal (c : Contact) (long : Bool) :=
  !competingR c.b c.ending && lengthOK c long && ClusterChanges.adjacent (join c.ending long)

-- connects: Panini.Certified.StemLength | Panini.Certified.ClusterChanges | legal_iff | After nuṭ the surviving stem quantity supplies the trigger for adjacent ṇ at the head of the ending.
theorem legal_iff (c : Contact) (long : Bool) :
    legal c long = true ↔ c.ending = .nam ∧ Quantity c.b c.vedic long := by
  simp only [legal,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    competes_iff,length_iff,join_iff]
  cases h : c.ending <;> simp

def spell (b : Base) (long : Bool) :=
  String.mk (b.left ++ [if long then 'ṝ' else 'ṛ','ṇ','ā','m'])

def finish (c : Contact) :=
  ([false,true].filter (legal c)).map fun l => (l,spell c.b l)

def Finished (c : Contact) (long : Bool) (w : String) :=
  c.ending = .nam ∧ Quantity c.b c.vedic long ∧
    w.toList = c.b.left ++ (if long then "ṝṇām" else "ṛṇām").toList

theorem finish_iff (c : Contact) (long : Bool) (w : String) :
    (long,w) ∈ finish c ↔ Finished c long w := by
  have both : long ∈ [false,true] := by cases long <;> decide
  have spelling : spell c.b long = w ↔
      w.toList = c.b.left ++ (if long then "ṝṇām" else "ṛṇām").toList := by
    rw [eq_comm,String.ext_iff]
    cases long <;> rfl
  simp only [finish,List.mem_map,List.mem_filter,legal_iff,Prod.mk.injEq]
  simp only [and_assoc,Finished]
  constructor
  · rintro ⟨_,_,h,q,rfl,s⟩
    exact ⟨h,q,spelling.mp s⟩
  · rintro ⟨h,q,s⟩
    exact ⟨long,both,h,q,rfl,spelling.mpr s⟩

theorem quantity_witness (b : Base) (v : Bool) :
    ∃ l, Quantity b v l := by
  cases b
  · exact ⟨false,.inl rfl⟩
  · exact ⟨false,.inl rfl⟩
  · exact ⟨false,trivial⟩
  · exact ⟨true,rfl⟩
  · exact ⟨true,rfl⟩

def second : Pass Contact Bool String where
  accepts c := c.ending = .nam
  allows := Finished
  run := finish
  checked := finish_iff
  progress c := by
    constructor
    · intro h
      obtain ⟨l,p⟩ := quantity_witness c.b c.vedic
      exact ⟨l,spell c.b l,h,p,by cases l <;> rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

theorem safe : first.Feeds second := by
  rintro i t c (h : Attached i t c)
  change c.ending = .nam
  rw [h.2.2]

def grammar := first.chain second safe

def Reading (i : Input) (l : Bool) (w : String) :=
  Domain i ∧ Quantity i.entry.base i.vedic l ∧
    w.toList = i.entry.base.left ++ (if l then "ṝṇām" else "ṛṇām").toList

-- connects: Panini.Whole.Cases | Panini.Certified.StemLength | sound_complete | A governed plural with the right operand generates exactly the licensed short and long readings with a full recorded ending history.
theorem sound_complete (i : Input) (t : Ticket) (c : Contact) (l : Bool) (w : String) :
    ((t,c,l),w) ∈ grammar.run i ↔
    t = (17,"ām") ∧ c = ⟨i.entry.base,i.vedic,.nam⟩ ∧ Reading i l w := by
  rw [grammar.checked]
  change Attached i t c ∧ Finished c l w ↔ _
  constructor
  · rintro ⟨⟨d,ht,rfl⟩,_,q,s⟩
    exact ⟨ht,rfl,d,q,s⟩
  · rintro ⟨ht,rfl,d,q,s⟩
    exact ⟨⟨d,ht,rfl⟩,rfl,q,s⟩

theorem words (i : Input) (w : String) :
    w ∈ grammar.outputs i ↔ ∃ l, Reading i l w := by
  rw [Pass.realizes]
  simp only [← grammar.checked,Prod.exists,sound_complete]
  simp

theorem progress (i : Input) : grammar.run i ≠ [] ↔ Domain i :=
  (grammar.productive i).symm

private theorem distinct_finish (c : Contact) : (second.outputs c).Nodup := by
  change ((finish c).map Prod.snd).Nodup
  have diff : spell c.b false ≠ spell c.b true := by cases c.b <;> decide
  cases a : legal c false <;> cases b : legal c true <;> simp [finish,a,b,diff]

/-- A general and a special license for the same long vowel never
duplicate a word. This includes both nṛ and Vedic numerals. -/
theorem distinct (i : Input) : (grammar.outputs i).Nodup := by
  rw [grammar,Pass.outputs_chain]
  change (((attach i).map Prod.snd).flatMap second.outputs).Nodup
  simp only [attach]
  split <;> simp [distinct_finish]

/-- No unbounded rule search: one attachment or none, then two fixed
candidate tests. Context and dependency scans recurse on finite lists. -/
theorem bound (i : Input) : (grammar.run i).length ≤ 2 := by
  change ((attach i).flatMap fun (t,c) =>
    (finish c).map fun (l,w) => ((t,c,l),w)).length ≤ 2
  unfold attach
  split
  · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_map,finish]
    exact List.length_filter_le _ _
  · simp

def sample (entry : Entry) (count : Nat) (vedic := false) : Input :=
  { entry, count, vedic, dep := ⟨1,[(⟨2,[.connection]⟩,1)]⟩ }

theorem controls :
    grammar.outputs (sample (.tri .feminine) 3) = ["tisṛṇām"] ∧
    grammar.outputs (sample (.catur .feminine) 4 true) = ["catasṛṇām","catasṝṇām"] ∧
    grammar.outputs (sample .nr 7) = ["nṛṇām","nṝṇām"] ∧
    grammar.outputs (sample .pitr 8) = ["pitṝṇām"] ∧
    grammar.outputs (sample .kartr 5) = ["kartṝṇām"] ∧
    grammar.outputs (sample (.tri .masculine) 3) = [] ∧
    grammar.outputs (sample (.tri .feminine) 4) = [] ∧
    grammar.outputs (sample .pitr 2) = [] ∧
    grammar.outputs {sample .nr 7 with elided := true} = [] ∧
    grammar.outputs {sample .nr 7 with before := [.material "pra"]} = [] ∧
    grammar.outputs {sample .nr 7 with before := [.material "pra"],start := 1} =
      ["nṛṇām","nṝṇām"] ∧
    grammar.outputs {sample .nr 7 with dep := ⟨2,[(⟨2,[.connection]⟩,1)]⟩} = [] ∧
    augment .tisr (some (.loc,.sg)) = .bare ∧
    augment .tisr (slot (17,"os")) = .bare ∧
    augment .tisr (slot (16,"ām")) = .bare ∧
    finish ⟨.tisr,false,.bare⟩ = [] := by decide

end Panini.Whole.LongStem
