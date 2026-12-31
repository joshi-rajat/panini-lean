import Panini.Whole.VipsaEvidence
import Panini.Certified.RootChanges
import Panini.Certified.WordJoins
import Panini.Certified.Feminines
import Panini.Certified.VowelStrength
import Panini.Certified.LexicalChanges
import Panini.Certified.Sandhi
import Panini.Grammar.Phonemes
import Panini.Batch.B008

/-!
# Distributive eka and a speaker's distress, 8.1.9–10

The Nyāsa on 8.1.9 presupposes the distributive doubling. The Kāśikā
on 10 attributes distress to the speaker. The Bālamanoramā explains
the two internal luk operations, then one fresh outer ending. Its
eka + ekayā analysis and the Kāśikā's gatagatā are tested below.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.9.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/

Domain: analyzed, coreferential feminine singular ṭāp members with
an underlying short-a stem, ordinary nonordinal sense, no special
aluk, secondary derivation or svāṅga history. We follow the productive
puṃvat branch only. A blocked or undocumented masculine match yields
no result on this branch. The lexical analysis, attested uses, semantic
facts and case are inputs. The key "eka" is the numeral. The two cells
are nominative and instrumental. Internal contact is continuous, with
initial e or a consonant. No degree, accent prediction, external sandhi,
interpretation of unannotated prose or other source of doubling.
-/

namespace Panini.Whole.EkaCopy

open Batch Certified Certified.Repetition
open B126 (Phone)

inductive Cell where
  | nominative | instrumental
  deriving DecidableEq

def slot : Cell → B063.Case
  | .nominative => .nom
  | .instrumental => .instr

def tag (c : Cell) := B063.sup (slot c) .sg

def spell (xs : List Phone) :=
  Integration.Nasal.spell (xs.map Grammar.Phonemes.from126)

/-- The stem is supplied up to its final a. Reports are keyed by the
utterance and the person whose attitude it expresses. Multiple reports
of the same attitude are one ground. The scene concerns this nominal. -/
structure Input where
  onset : Phone
  rest : List Phone
  cell : Cell
  sense : Nat
  masculineUses : List (Nat × String)
  scene : Vipsa.Scene
  utterance : Nat
  speaker : Nat
  reports : List (Nat × Nat × Attitude)
  isName : Bool := false
  isClass : Bool := false

def base (x : Input) := x.onset :: x.rest
def male (x : Input) := spell (base x ++ [.p .a])
def female (x : Input) := spell (base x ++ [.aa])

/-- The shared key identifies the lexeme. The feminine reflex and
underlying case ending are separate constituents of each whole form. -/
def word (x : Input) : Form :=
  {key := male x, ending := ["ā",tag x.cell]}

inductive Ground where
  | distributive (key : Vipsa.Key)
  | distress
  deriving DecidableEq

def Evidence (x : Input) : Ground → Prop
  | .distributive k => Vipsa.Covers x.scene k ∧ male x = "eka"
  | .distress => (x.utterance,x.speaker,Attitude.distress) ∈ x.reports

def transfer (p : Echo.Pair) (w : List Work) :=
  match p.copies.copies with
  | [a,b] => eka ⟨⟨8,1,4⟩,.whole,a,b,w⟩
  | _ => false

def voice (x : Input) :=
  if x.reports.contains (x.utterance,x.speaker,Attitude.distress) then
    Attitude.distress else .other

def lament (x : Input) (p : Echo.Pair) (w : List Work) :=
  Echo.valid ⟨10,word x,[]⟩ (word x) p &&
    distress ⟨{form := word x,category := .sup,speaker := voice x},
      {p.copies with work := w}⟩

theorem transfer_iff (x : Input) (w : List Work) :
    transfer (Echo.pair (word x)) w = true ↔
      male x = "eka" ∧ w = [.firstSupLoss,.bahuvrihiMasculine] := by
  change eka ⟨⟨8,1,4⟩,.whole,word x,word x,w⟩ = true ↔ _
  simp [exactEka.iff_spec,EkaSpec,Twins,word]

theorem lament_iff (x : Input) (p : Echo.Pair) (w : List Work) :
    lament x p w = true ↔ Evidence x .distress ∧ p = Echo.pair (word x) ∧
      w = [.firstSupLoss,.bahuvrihiMasculine] := by
  have a : Echo.valid ⟨10,word x,[]⟩ (word x) p = true ↔
      p = Echo.pair (word x) := by simp [Echo.accepted,Echo.presentation,Echo.scope]
  simp only [lament,Bool.and_eq_true,a]
  by_cases h : p = Echo.pair (word x)
  · subst p
    simp [exactDistress.iff_spec,DistressSpec,← repeat_iff,
      Evidence,voice,Echo.pair,repeatForm]
  · simp [h]

/-- Keep the cause of every doubling even if two causes yield the
same text. The 8.1.9 branch runs 8.1.4 on the full inflected form. -/
def starts (x : Input) : List (Ground × Echo.Pair) :=
  let dist := (Vipsa.generate x.scene (word x) []).filter
    fun z => transfer z.2 asBahuvrihi
  let p := Echo.pair (word x)
  (dist.map fun z => (Ground.distributive z.1,z.2)) ++
    (if lament x p asBahuvrihi then [(.distress,p)] else [])

-- connects: Panini.Whole.VipsaEvidence | Panini.Certified.Repetition | starts_iff | Keep all distributive predications licensing eka, plus the independently established speaker ground.
theorem starts_iff (x : Input) (g : Ground) (p : Echo.Pair) :
    (g,p) ∈ starts x ↔ Evidence x g ∧ p = Echo.pair (word x) := by
  have h : Vipsa.withDegree (word x) [] = word x := rfl
  cases g with
  | distributive k =>
    simp only [starts,List.mem_append,List.mem_map,List.mem_filter,Prod.exists,
      Prod.mk.injEq,Ground.distributive.injEq,Vipsa.complete,h]
    by_cases hp : p = Echo.pair (word x)
    · subst p
      split <;> simp [Evidence,transfer_iff,asBahuvrihi]
    · split <;> simp [hp]
  | distress =>
    simp only [starts,List.mem_append,List.mem_map,Prod.exists,Prod.mk.injEq]
    split <;> rename_i he <;> simp [lament_iff,asBahuvrihi] at he <;>
      simp [he]

/-! ## Execute the two instructions on the same copies -/

def internalCase : Cell → RootChanges.GrCase
  | .nominative => .first
  | .instrumental => .third

def strip (x : Input) (a : Form) :=
  a.key == male x && a.ending == ["ā",tag x.cell] &&
  Feminines.inflect ⟨.tap,female x,slot x.cell,.sg,female x,tag x.cell⟩ &&
  RootChanges.internalLuk ⟨.sup (internalCase x.cell) .sg,.pratipadika,.luk⟩

theorem strip_word (x : Input) : strip x (word x) = true := by
  simp [strip,word,Feminines.exactSup.iff_spec,Feminines.isInflection,
    Feminines.Nominal,tag,RootChanges.exactInternal.iff_spec,RootChanges.internalSpec]

/-- No pronoun prohibition, compound-final affix, or karmadhāraya
reinstatement enters this model. Both copies share the same referent. -/
def comparison (x : Input) (a : Form) : WordJoins.History :=
  let f : WordJoins.Feminine :=
    {form := female x,basis := x.sense,masculine := x.masculineUses,
     site := .member .bahuvrihi,next := female x,nextFeminine := true}
  {proposal := ⟨f,a.key⟩,
   name := x.isName,jati := x.isClass,out := female x}

def pumvat (x : Input) (a : Form) :=
  let h := comparison x a
  WordJoins.masculine WordJoins.agreement h.proposal &&
    !WordJoins.veto WordJoins.fixedUse h && !WordJoins.veto WordJoins.classWord h

def Attested (x : Input) :=
  (x.sense,male x) ∈ x.masculineUses ∧ female x ∉ B145.priyadi ∧
  x.isName = false ∧ x.isClass = false

theorem gender_iff (x : Input) : pumvat x (word x) = true ↔ Attested x := by
  have a : WordJoins.masculine WordJoins.agreement
      (comparison x (word x)).proposal = true ↔
      (x.sense,male x) ∈ x.masculineUses ∧ female x ∉ B145.priyadi := by
    simp [WordJoins.exactAgreement.iff_spec,WordJoins.Agreement,WordJoins.Equivalent,
      WordJoins.Inside,comparison,word]
  cases h : WordJoins.masculine WordJoins.agreement (comparison x (word x)).proposal with
  | false =>
    rw [h] at a
    simp only [pumvat,h,Bool.false_and,Bool.false_eq_true,false_iff,Attested]
    exact fun ⟨i,j,_⟩ => Bool.false_ne_true (a.mpr ⟨i,j⟩)
  | true =>
    obtain ⟨i,j⟩ := a.mp h
    have k : WordJoins.prior (comparison x (word x)) = true := by
      simp [WordJoins.prior,show (comparison x (word x)).additional = false from rfl,h]
    simp only [pumvat,h,WordJoins.veto,k]
    have nm : female x ≠ "mānin" := by
      intro e
      simp only [female,spell,List.map_append,Grammar.Phonemes.spell_append] at e
      have q := congrArg (fun w : String => w.data.getLast?) e
      change ((_ ++ "ā" : String).data.getLast?) = some 'n' at q
      simp [String.data_append,show "ā".data = ['ā'] from rfl] at q
    simp [Attested,i,j,WordJoins.fixedUse,WordJoins.classWord,comparison,WordJoins.manin,nm]

/-- Visible record after deletion of both internal suP slots, before
the outer ending is realized. Only the first member has changed gender. -/
structure Members where
  left : List Phone
  right : List Phone
  outer : String
  deriving DecidableEq

def members (x : Input) : Members :=
  ⟨base x ++ [.p .a],base x ++ [.aa],tag x.cell⟩

def adjust (x : Input) (p : Echo.Pair) (w : List Work) : Option Members :=
  match p.copies.copies with
  | [a,b] =>
    if w == asBahuvrihi && strip x a && strip x b && pumvat x a then
      some ⟨base x ++ [.p .a],base x ++ [.aa],tag x.cell⟩
    else none
  | _ => none

theorem adjust_iff (x : Input) (w : List Work) (m : Members) :
    adjust x (Echo.pair (word x)) w = some m ↔
      w = [.firstSupLoss,.bahuvrihiMasculine] ∧ Attested x ∧ m = members x := by
  simp [adjust,Echo.pair,repeatForm,List.replicate,strip_word,gender_iff,
    asBahuvrihi,members,eq_comm (a := m),and_assoc]

/-! ## Internal contact and one external inflection -/

/-- Leave the final ā of the right member out of the returned stem
segment. It can be affected by the new outer ending. -/
def junction (m : Members) : Option (List Phone) :=
  match m.left.getLast?,m.right.getLast?,m.right.dropLast with
  | some (.p .a),some .aa,i::r =>
    if i.hal then some (m.left ++ (i::r))
    else if i == .p .e &&
        Sandhi.elevated ⟨Sandhi.basic .a,.ordinary i,true,[Sandhi.basic .ai]⟩
    then some (m.left.dropLast ++ (.p .ai :: r))
    else none
  | _,_,_ => none

def Contact (x : Input) := x.onset = .p .e ∨ x.onset.hal = true

def interior (x : Input) : List Phone :=
  if x.onset = .p .e then base x ++ (.p .ai :: x.rest)
  else (base x ++ [.p .a]) ++ base x

theorem junction_iff (x : Input) (j : List Phone) :
    junction (members x) = some j ↔ Contact x ∧ j = interior x := by
  have v : Sandhi.elevated
      ⟨Sandhi.basic .a,.ordinary (.p .e),true,[Sandhi.basic .ai]⟩ = true := by decide
  have z : (Phone.p .e).hal = false := by decide
  simp only [junction,members,List.getLast?_concat,List.dropLast_concat]
  by_cases e : x.onset = .p .e
  · simp [base,Contact,interior,e,v,z,eq_comm (a := j)]
  · cases d : x.onset.hal <;>
      simp [base,Contact,interior,e,d,eq_comm (a := j)]

def taught : Cell → List B008.Phone
  | .nominative => [.c .s,.v .u .unspecified true]
  | .instrumental => [.c (.stop .retroflex .voiceless),B008.oral .aa]

def residue (c : Cell) := B008.surface (.affix false true) (taught c)

def instrumentalE :=
  VowelStrength.apE
    {last := .aa,history := .ap,gender := .feminine,
     right := [.a],ending := .sg .ta,proposed := VowelStrength.change .e}

def expand (xs : List Phone) :=
  Sandhi.beforeVowel Sandhi.ec
    ⟨Sandhi.basic .e,Sandhi.aa,true,xs.map Sandhi.Letter.ordinary⟩

/-- The nominative loses the s left after elimination of the marker.
In the instrumental 7.3.105 on āP supplies e, then e + ā gives ayā. -/
def inflect (c : Cell) (j : List Phone) (ending : String) : Option String :=
  let stem := spell (j ++ [.aa])
  if Feminines.inflect ⟨.stem,stem,slot c,.sg,stem,ending⟩ then
    match c,residue c with
    | .nominative,[.c .s] =>
      if LexicalChanges.loss68 ⟨j,.aa,.aap,.su,false,.p .s,[],j ++ [.aa]⟩
      then some stem else none
    | .instrumental,[.v .aa _ false] =>
      let tail : List Phone := [.p .a,.p .y,.aa]
      if instrumentalE && expand tail then some (spell (j ++ tail)) else none
    | _,_ => none
  else none

def cadence : Cell → List Phone
  | .nominative => [.aa]
  | .instrumental => [.p .a,.p .y,.aa]

theorem inflect_iff (c : Cell) (j : List Phone) (ending w : String) :
    inflect c j ending = some w ↔
      ending = tag c ∧ w = spell (j ++ cadence c) := by
  have h : LexicalChanges.loss68 ⟨j,.aa,.aap,.su,false,.p .s,[],j ++ [.aa]⟩ = true := by
    simp [LexicalChanges.exactEnding.iff_spec,LexicalChanges.EndingLoss,
      show (Phone.p .s).hal = true by decide]
  have su : residue .nominative = [.c .s] := by decide
  have ta : residue .instrumental = [B008.oral .aa] := by decide
  have e : instrumentalE = true := by decide
  have ay : expand [.p .a,.p .y,.aa] = true := by decide
  cases c <;> simp [inflect,Feminines.exactSup.iff_spec,Feminines.isInflection,
    Feminines.Nominal,tag,cadence,su,ta,B008.oral,h,e,ay,eq_comm (a := w)]

def surface (c : Cell) (m : Members) :=
  (junction m).bind fun j => inflect c j m.outer

def text (x : Input) := spell (interior x ++ cadence x.cell)

theorem surface_iff (x : Input) (w : String) :
    surface x.cell (members x) = some w ↔ Contact x ∧ w = text x := by
  simp only [surface,Option.bind_eq_some,junction_iff,inflect_iff]
  simp [members,text,and_assoc]

/-! ## Connected grammar -/

abbrev Trace := Ground × Echo.Pair × List Work × Members

def run (x : Input) : List (Trace × String) :=
  (starts x).filterMap fun (g,p) =>
    (adjust x p asBahuvrihi).bind fun m =>
      (surface x.cell m).map fun w => ((g,p,asBahuvrihi,m),w)

def number : Ground → Nat
  | .distributive _ => 4
  | .distress => 10

def Raw (x : Input) (g : Ground) (p : Echo.Pair) :=
  Echo.Copies ⟨number g,word x,[]⟩ (word x) p

theorem raw_iff (x : Input) (g : Ground) (p : Echo.Pair) :
    Raw x g p ↔ p = Echo.pair (word x) := by
  cases g <;> simp [Raw,Echo.presentation,Echo.scope,number]

def Domain (x : Input) :=
  Contact x ∧ Attested x ∧ ∃ g, Evidence x g

/-- Declarative relation on evidence, the unadjusted whole copies,
the exact transferred work, the two bare members and the surface. -/
def Allows (x : Input) (t : Trace) (w : String) :=
  Evidence x t.1 ∧ Raw x t.1 t.2.1 ∧
  t.2.2.1 = [.firstSupLoss,.bahuvrihiMasculine] ∧
  Attested x ∧ t.2.2.2 = members x ∧ Contact x ∧ w = text x

-- connects: Panini.Whole.VipsaEvidence | Panini.Certified.WordJoins | complete | From whole copies to the attested masculine first member and a single inflected surface, retaining each source.
theorem complete (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Allows x t w := by
  rcases t with ⟨g,p,work,m⟩
  simp only [run,List.mem_filterMap,Prod.exists,starts_iff,
    Option.bind_eq_some,Option.map_eq_some',Prod.mk.injEq,Allows,raw_iff]
  constructor
  · rintro ⟨g',p',⟨hg,rfl⟩,m',hm,w',hw,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
    obtain ⟨_,ha,rfl⟩ := (adjust_iff ..).mp hm
    exact ⟨hg,rfl,rfl,ha,rfl,(surface_iff ..).mp hw⟩
  · rintro ⟨hg,rfl,rfl,ha,rfl,hc,rfl⟩
    exact ⟨g,_,⟨hg,rfl⟩,_,(adjust_iff ..).mpr ⟨rfl,ha,rfl⟩,_,
      (surface_iff ..).mpr ⟨hc,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,rfl⟩

/-- Every licensed earlier pair continues on this branch once the
lexical and contact hypotheses hold. This includes each distinct key. -/
theorem continues {x : Input} {g : Ground} {p : Echo.Pair}
    (h : (g,p) ∈ starts x) (a : Attested x) (c : Contact x) :
    ((g,p,asBahuvrihi,members x),text x) ∈ run x := by
  obtain ⟨hg,hp⟩ := (starts_iff ..).mp h
  exact (complete ..).mpr ⟨hg,(raw_iff ..).mpr hp,rfl,a,rfl,c,rfl⟩

def grammar : Pass Input Trace String where
  accepts := Domain
  allows := Allows
  run := run
  checked := complete
  progress x := by
    constructor
    · rintro ⟨c,a,g,e⟩
      exact ⟨(g,Echo.pair (word x),asBahuvrihi,members x),text x,
        e,(raw_iff ..).mpr rfl,rfl,a,rfl,c,rfl⟩
    · rintro ⟨t,_,h,_,_,a,_,c,_⟩
      exact ⟨c,a,t.1,h⟩

theorem words (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Domain x ∧ w = text x := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨t,h,_,_,a,_,c,k⟩
    exact ⟨⟨c,a,t.1,h⟩,k⟩
  · rintro ⟨⟨c,a,g,h⟩,rfl⟩
    exact ⟨(g,Echo.pair (word x),asBahuvrihi,members x),
      h,(raw_iff ..).mpr rfl,rfl,a,rfl,c,rfl⟩

private theorem short {α : Type} [DecidableEq α] (xs : List α) :
    (Unknown.unique xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [Unknown.unique]
  | cons a xs ih =>
    rw [Unknown.unique,List.length_cons]
    split
    · exact Nat.le_succ_of_le ih
    · exact Nat.succ_le_succ ih

/-- No feedback to a copying rule. Each pivot key contributes at most
one output, and the speaker test contributes at most one more. All
scans are of finite input lists and all remaining edits are acyclic. -/
theorem bounded (x : Input) : (run x).length ≤ x.scene.records.length + 1 := by
  have h : (Vipsa.pivot x.scene).length ≤ x.scene.records.length := by
    unfold Vipsa.pivot
    cases x.scene.targets.head? with
    | none => simp
    | some i =>
      rw [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      unfold Vipsa.atTarget
      refine Nat.le_trans (short _) ?_
      rw [List.length_map]
      exact List.length_filter_le ..
  have v : (Vipsa.generate x.scene (word x) []).length ≤ x.scene.records.length := by
    unfold Vipsa.generate
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) h
  unfold run
  refine Nat.le_trans (List.length_filterMap_le ..) ?_
  simp only [starts,List.length_append,List.length_map]
  refine Nat.add_le_add (Nat.le_trans (List.length_filter_le ..) v) ?_
  split <;> simp

/-- The eka + ekayā contact obscures the change of the first ā to a.
The precontact record still forces both quantities in every accepted
history, even when the final spelling alone would be ambiguous. -/
theorem quantities {x : Input} {t : Trace} {w : String} (h : (t,w) ∈ run x) :
    t.2.2.2.left.getLast? = some (.p .a) ∧
    t.2.2.2.right.getLast? = some .aa ∧ t.2.2.2.outer = tag x.cell := by
  obtain ⟨_,_,_,_,m,_⟩ := (complete ..).mp h
  rw [m]
  simp [members,List.getLast?_concat]

namespace Examples

def offerKey : Vipsa.Key := ⟨1,.action,"juhoti"⟩

def offering : Input :=
  {onset := .p .e,rest := [.p .k],cell := .instrumental,
   sense := 1,masculineUses := [(1,"eka")],
   scene := ⟨[3,4],[(offerKey,3),(offerKey,4)]⟩,
   utterance := 40,speaker := 8,reports := []}

def gone : Input :=
  {onset := .p .g,rest := [.p .a,.p .t],cell := .nominative,
   sense := 2,masculineUses := [(2,"gata")],scene := ⟨[],[]⟩,
   utterance := 41,speaker := 8,reports := [(41,8,.distress)]}

def lost : Input :=
  {gone with
    onset := .p .n,rest := [.p .a,.p .«ṣ»,.p .«ṭ»],
    masculineUses := [(2,"naṣṭa")]}

def inspect (x : Input) :=
  (run x).map fun (t,w) =>
    (t.1,spell t.2.2.2.left,spell t.2.2.2.right,t.2.2.2.outer,w)

theorem forms :
    inspect offering = [(.distributive offerKey,"eka","ekā","ṭā","ekaikayā")] ∧
    inspect gone = [(.distress,"gata","gatā","su","gatagatā")] ∧
    grammar.outputs lost = ["naṣṭanaṣṭā"] := by decide +kernel

/-- The two records must support one predication. Distress seen
in the referent, another utterance or the wrong attitude fails. -/
theorem missingEvidence :
    grammar.outputs {offering with
      scene := ⟨[3,4],[(offerKey,3),({offerKey with id := 2},4)]⟩} = [] ∧
    grammar.outputs {offering with scene := ⟨[3,3],[(offerKey,3)]⟩} = [] ∧
    grammar.outputs {gone with
      scene := offering.scene,
      reports := [(41,3,.distress),(40,8,.distress),(41,8,.anger)]} = [] := by
  decide +kernel

theorem blocked :
    grammar.outputs {gone with masculineUses := [(1,"gata"),(2,"naṣṭa")]} = [] ∧
    grammar.outputs {gone with isName := true} = [] ∧
    grammar.outputs {gone with isClass := true} = [] ∧
    adjust offering (Echo.pair (word offering)) (asBahuvrihi ++ [.suppressPronoun]) = none ∧
    adjust gone (Echo.pair (word gone)) asKarmadharaya = none ∧
    surface .instrumental {members offering with outer := "su"} = none := by
  decide +kernel

/-- Artificial evidence with two distinct sources tests preservation
of histories. Repeating a report alone does not add another path. -/
theorem overlapping :
    let x := {offering with reports := [(40,8,.distress),(40,8,.distress)]}
    (run x).map (fun z => (z.1.1,z.2)) =
      [(.distributive offerKey,"ekaikayā"),(.distress,"ekaikayā")] := by
  decide +kernel

end Examples
end Panini.Whole.EkaCopy
