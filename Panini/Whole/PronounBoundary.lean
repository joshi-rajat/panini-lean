import Panini.Certified.Technical
import Panini.Certified.Sandhi
import Panini.Certified.PronounScope
import Panini.Certified.PronounChanges
import Panini.Certified.RootChanges
import Panini.Whole.LastTone
import Panini.Whole.CompoundBoundaryCase

/-!
# Selecting a term and selecting a sound

At a directed genitive substitution, locate the operand relative to
the indicated occurrence. Then classify the marked replacement. A
single-site change at either edge transfers to a lone sound. On a
longer term the two directions need not agree. A whole replacement
needs no edge transfer, even if it would give the same spelling.

The input is already analyzed. The occurrence IDs in an ordered list
distinguish homophones. The site tests use SLP1, one character per sound,
with separately identified markers. This fragment assumes a genitive
substituend and an operative locative or ablative instruction, before
any subsequent independent sandhi. It does not resolve conflicts
between competing prescriptions. See Certified.Technical on 1.1.52–55
and 1.1.66–67 and Certified.PronounScope on 1.1.21.
-/
namespace Panini.Whole.PronounBoundary
open Batch Certified
open Technical (Form SingleSite Adjacent)
open B004 (Citation pronounced bare)
open PronounScope (Edge)

/-- Unit identifiers are character codes. The replacement is constant
once the prescription and its marked citation have been chosen. -/
def alone (side : Edge) (old : Form) (t : Citation) (z : Form) :=
  PronounScope.transferRun
    ⟨side,old.map Char.toNat,fun _ => (pronounced t).map Char.toNat,z.map Char.toNat⟩

theorem alone_iff (side : Edge) (old : Form) (t : Citation) (z : Form) :
    alone side old t z = true ↔ old.length = 1 ∧ z = pronounced t := by
  have inj : z.map Char.toNat = (pronounced t).map Char.toNat ↔ z = pronounced t := by
    constructor
    · intro h
      simpa [List.map_map,Function.comp_def] using congrArg (List.map Char.ofNat) h
    · rintro rfl; rfl
  rw [alone,PronounScope.exactTransfer.iff_spec]
  cases old with
  | nil => simp [PronounScope.transferred]
  | cons x xs => cases xs <;> simp [PronounScope.transferred,inj]

def frame : Edge → Technical.Frame
  | .initial => .afterAblative
  | .final => .independent

def edgeTest (side : Edge) (old : Form) (t : Citation) (z : Form) :=
  match side with
  | .initial => Technical.initialRun ⟨.afterAblative,old,t,z⟩
  | .final => Technical.finalRun ⟨.independent,old,t,z⟩

def EdgeResult (side : Edge) (old : Form) (t : Citation) (z : Form) :=
  match side with
  | .initial => ∃ a r, old = a :: r ∧ z = pronounced t ++ r
  | .final => ∃ l a, old = l ++ [a] ∧ z = l ++ pronounced t

theorem edge_iff (side : Edge) (old : Form) (t : Citation) (z : Form) :
    edgeTest side old t z = true ↔ SingleSite t ∧ EdgeResult side old t z := by
  cases side
  · rw [edgeTest,Technical.exactInitial.iff_spec,Technical.initialSpec,and_iff_right rfl]
    rfl
  · rw [edgeTest,Technical.exactFinal.iff_spec,Technical.finalSpec,and_iff_right rfl]
    rfl

inductive Span where
  | whole | transferred | edge
  deriving DecidableEq

/-- Identify the extent from the live term and the proposed output.
In particular, a mistaken singleton output cannot fall back to the
ordinary multi-segment procedure. -/
def classify (side : Edge) (old : Form) (t : Citation) (z : Form) : Option Span :=
  if Technical.entireRun ⟨frame side,old,t,z⟩ then some .whole
  else if !Technical.allOf t && alone side old t z then some .transferred
  else if old.length > 1 && edgeTest side old t z then some .edge
  else none

def Reading (side : Edge) (old : Form) (t : Citation) (z : Form) : Span → Prop
  | .whole => (∃ a r, old = a :: r) ∧ ¬Technical.Ng t ∧ Technical.Extended t ∧ z = pronounced t
  | .transferred => SingleSite t ∧ (∃ a, old = [a]) ∧ z = pronounced t
  | .edge => 1 < old.length ∧ SingleSite t ∧ EdgeResult side old t z

theorem classify_iff (side : Edge) (old : Form) (t : Citation) (z : Form) (s : Span) :
    classify side old t z = some s ↔ Reading side old t z s := by
  have whole : Technical.entireRun ⟨frame side,old,t,z⟩ = true ↔
      Reading side old t z .whole := Technical.exactEntire.iff_spec _
  have one : (!Technical.allOf t && alone side old t z) = true ↔
      Reading side old t z .transferred := by
    rw [Bool.and_eq_true,Technical.one_iff,alone_iff,List.length_eq_one_iff,Reading]
  have many : (old.length > 1 && edgeTest side old t z) = true ↔
      Reading side old t z .edge := by
    rw [Bool.and_eq_true,decide_eq_true_eq,edge_iff,Reading]
  rw [classify]
  by_cases entire : Reading side old t z .whole
  · have ns : ¬SingleSite t := fun h => h.elim entire.2.1 (fun hn => hn entire.2.2.1)
    rw [if_pos (whole.mpr entire)]
    cases s <;> simp [entire,Reading,ns] <;> exact entire
  rw [if_neg (mt whole.mp entire)]
  by_cases single : Reading side old t z .transferred
  · obtain ⟨v,hv⟩ := single.2.1
    rw [if_pos (one.mpr single)]
    cases s
    · simp [entire]
    · simp [single]
    · simp [Reading,hv]
  rw [if_neg (mt one.mp single)]
  cases s <;> split <;> simp_all

def check (q : Technical.Context) (old : Form) (t : Citation) (z : Form) : Option Span :=
  if Technical.ablRun q then classify .initial old t z
  else if Technical.locRun q then classify .final old t z
  else none

def Directed (q : Technical.Context) (old : Form) (t : Citation) (z : Form) (s : Span) :=
  (q.direction = .abl ∧ Adjacent q.units q.reference q.operand ∧ Reading .initial old t z s) ∨
  (q.direction = .loc ∧ Adjacent q.units q.operand q.reference ∧ Reading .final old t z s)

-- connects: Panini.Certified.Technical | Panini.Certified.PronounScope | check_iff | Locate the adjacent occurrence first, then distinguish whole replacement from an ordinary edge or a transferred singleton edit.
theorem check_iff (q : Technical.Context) (old : Form) (t : Citation) (z : Form) (s : Span) :
    check q old t z = some s ↔ Directed q old t z s := by
  unfold check
  split
  · rename_i h
    obtain ⟨d,a⟩ := (Technical.exactAblative.iff_spec _).mp h
    simp [Directed,d,a,classify_iff]
  · rename_i h
    have no := mt (Technical.exactAblative.iff_spec _).mpr h
    split
    · rename_i l
      obtain ⟨d,a⟩ := (Technical.exactLocative.iff_spec _).mp l
      simp [Directed,d,a,classify_iff]
    · rename_i l
      have nl := mt (Technical.exactLocative.iff_spec _).mpr l
      simp only [Technical.ablSpec,Technical.locSpec] at no nl
      simp [Directed,← and_assoc,no,nl]

/-- In the common single-sound case the old length alone distinguishes
an ordinary edit from transfer. In particular the unchanged prefix and
the untouched suffix have no prescribed length. -/
def Kind (rest : Form) (s : Span) :=
  (rest = [] ∧ s = .transferred) ∨ (rest ≠ [] ∧ s = .edge)

def narrow (c : Char) : Citation := [.said c]

theorem narrow_ok (v : Char) : SingleSite (narrow v) := by
  right
  simp [Technical.Extended,narrow,B004.pronounced]

theorem last_iff (u : Form) (v y : Char) (z : Form) (s : Span) :
    Reading .final (u ++ [v]) (narrow y) z s ↔ Kind u s ∧ z = u ++ [y] := by
  have h : EdgeResult .final (u ++ [v]) (narrow y) z ↔ z = u ++ [y] := by
    constructor
    · rintro ⟨l,a,e,k⟩
      have d := congrArg List.dropLast e
      simp at d
      subst l
      exact k
    · intro k; exact ⟨u,v,rfl,k⟩
  have one : (∃ a, u ++ [v] = [a]) ↔ u = [] := by
    rw [← List.length_eq_one_iff]; simp
  cases s <;> simp [Reading,Kind,narrow_ok,h,one]
  · simp [Technical.Extended,narrow,B004.pronounced]
  · rintro rfl; rfl
  · simp [List.length_pos_iff]

theorem initial_iff (u : Form) (v y : Char) (z : Form) (s : Span) :
    Reading .initial (v :: u) (narrow y) z s ↔ Kind u s ∧ z = y :: u := by
  cases s <;> simp [Reading,Kind,narrow_ok,EdgeResult]
  · simp [Technical.Extended,narrow,B004.pronounced]
  · rintro rfl; rfl
  · simp [List.length_pos_iff,and_assoc,narrow,B004.pronounced]

example :
    let q : Technical.Context := ⟨.abl,[0,1],0,1⟩
    check q ['a'] (narrow 'i') ['i'] = some .transferred ∧
    check q ['a'] [.marked 'S',.said 'i'] ['i'] = some .whole ∧
    check q ['a','s'] (narrow 'i') ['i','s'] = some .edge ∧
    check q ['a','s'] (narrow 'i') ['a','i'] = none ∧
    check q [] (narrow 'i') ['i'] = none ∧
    check {q with units := [0,2,1]} ['a'] (narrow 'i') ['i'] = none := by decide

-- The same two audible sounds can occupy one site or the whole term.
example :
    let q : Technical.Context := ⟨.loc,[2,3],3,2⟩
    let marked := bare "An" ++ [.marked 'N']
    check q "mAtf".toList marked "mAtAn".toList = some .edge ∧
    check q "mAtf".toList (bare "An") "mAtAn".toList = none ∧
    check q "mAtf".toList (bare "An") "An".toList = some .whole ∧
    check q ['f'] marked "An".toList = some .transferred ∧
    check q "hi".toList Technical.tatang "tAt".toList = some .whole := by decide

/-! ## A locative direction on a one-sound or longer term

As in B004 on 1.1.66, ask for the local yaṇ proposal at a connected
vowel contact. We give the unqualified proposal of 6.1.77, before
possible competing mergers or lexical exceptions. In this section
all sounds at the contact use their unlengthened representatives.
The rest of either term is arbitrary. -/
namespace Glide

structure Input where
  order : List Nat
  source : Nat
  following : Nat
  pre : Form
  last : Sound
  first : Sound
  rest : Form
  connected : Bool := true

def contact (x : Input) (glide : Sound) :=
  Sandhi.beforeVowel Sandhi.yan ⟨Sandhi.basic x.last,Sandhi.basic x.first,x.connected,
    [Sandhi.basic glide,Sandhi.basic x.first]⟩

def Pair (x : Input) (glide : Sound) :=
  (x.last = .i ∧ glide = .y) ∨ (x.last = .u ∧ glide = .v) ∨
  (x.last = .«ṛ» ∧ glide = .r) ∨ (x.last = .«ḷ» ∧ glide = .l)

theorem contact_iff (x : Input) (glider : Sound) :
    contact x glider = true ↔
      x.connected = true ∧ Sandhi.Ac (Sandhi.basic x.first) ∧ Pair x glider := by
  rw [contact,Sandhi.exactGlide.iff_spec]
  simp only [Sandhi.BeforeVowel,Sandhi.MapsTo,Sandhi.Letter.base,Sandhi.basic,
    B126.Phone.radical,Option.some.injEq,exists_eq_left]
  have cancel (x y : Sandhi.Letter) (m : List Sandhi.Letter) :
      [x,y] = m ++ [y] ↔ [x] = m := by
    exact List.append_left_inj (s₁ := [x]) (s₂ := m) [y]
  simp [cancel,Sandhi.yanRows,Pair,Sandhi.basic]

def run (x : Input) (glider : Sound) : Option (Span × Form) :=
  if contact x glider then
    let q : Technical.Context := ⟨.loc,x.order,x.following,x.source⟩
    let new := x.pre ++ [B165.letter glider]
    (check q (x.pre ++ [B165.letter x.last]) (narrow (B165.letter glider)) new).map fun s =>
      (s,new ++ B165.letter x.first :: x.rest)
  else none

-- connects: Panini.Certified.PronounScope | Panini.Certified.Sandhi | Glide.run_iff | A yaṇ proposal on the immediately preceding term uses transfer exactly when the ik vowel is the entire term.
theorem run_iff (x : Input) (glider : Sound) (s : Span) (z : Form) :
    run x glider = some (s,z) ↔
      x.connected = true ∧ Sandhi.Ac (Sandhi.basic x.first) ∧ Pair x glider ∧
      Adjacent x.order x.source x.following ∧ Kind x.pre s ∧
      z = x.pre ++ B165.letter glider :: B165.letter x.first :: x.rest := by
  unfold run
  by_cases h : contact x glider = true
  · obtain ⟨a,b,d⟩ := (contact_iff _ _).mp h
    simp [h,a,b,d,Option.map_eq_some',check_iff,Directed,last_iff,eq_comm (b := z),and_assoc]
    intro _
    constructor
    · rintro ⟨_,k,rfl,e⟩; exact ⟨k,e⟩
    · rintro ⟨k,e⟩; exact ⟨_,k,rfl,e⟩
  · rw [if_neg h]
    apply iff_of_false (by simp)
    exact fun q => h ((contact_iff _ _).mpr ⟨q.1,q.2.1,q.2.2.1⟩)

private def sample : Input := ⟨[4,2],4,2,[],.i,.a,['t'],true⟩

example :
    run sample .y = some (.transferred,"yat".toList) ∧
    run {sample with pre := "daD".toList} .y = some (.edge,"daDyat".toList) ∧
    run {sample with order := [4,1,2]} .y = none ∧
    run {sample with first := .t} .y = none ∧ run sample .v = none := by decide

end Glide

/-! ## Why the n and a survive in āsīna

For this reading of 7.2.83 take ās in the sitting sense with a
surviving middle participle. The laṭ test and marker removal for
śānac are shared with Whole.LastTone. No indh-specific analysis or
pitch is carried over. The input supplies the already prepared stem
and the ordered constituent occurrences after intervening operations.
The Nyāsa cited in Certified.PronounChanges.exactSeat explicitly uses
the initial-site instruction. The suffix is checked in SLP1, then
the grammatical constituents in IAST before any further operation.
-/
namespace Sitting

structure Input where
  event : LastTone.Frame
  pre : Form
  sense : PronounChanges.Origin
  units : List Nat
  root : Nat
  affix : Nat

def vowel : Char → Char
  | 'A' => 'ā' | 'I' => 'ī' | x => x

def host (x : Input) := x.pre ++ ['ā','s']

def slot (x : Input) : Technical.Context := ⟨.abl,x.units,x.root,x.affix⟩

def segment := (LastTone.suffixText .shanac).toList

def verbal (x : Input) (z : Form) : PronounChanges.Verbal :=
  ⟨host x,x.sense,segment.map vowel,[.sarvadhatuka],[.«ś»,.c],false,(host x,z.map vowel)⟩

def run (x : Input) (z : Form) : Option (Span × Form) :=
  if LastTone.substitute x.event then
    (check (slot x) segment (narrow 'I') z).bind fun s =>
      let v := verbal x z
      if PronounChanges.seat v then some (s,v.result.1 ++ v.result.2) else none
  else none

theorem checked (x : Input) (z : Form) (s : Span) :
    check (slot x) segment (narrow 'I') z = some s ↔
      Adjacent x.units x.root x.affix ∧ s = .edge ∧ z = "Ina".toList := by
  have a : segment = ['A','n','a'] := by
    rw [segment,(LastTone.homograph .shanac).2.2.1]
    rfl
  simp [check_iff,Directed,slot,a,initial_iff,Kind]

def Permitted (x : Input) :=
  Tense.Present x.event.time ∧ LastTone.Context x.event ∧
    Adjacent x.units x.root x.affix ∧ x.sense = .sit

-- connects: Panini.Certified.Technical | Panini.Certified.PronounChanges | Sitting.run_iff | Apply 7.2.83 to the actual āna left by śānac, preserving the two sounds after the ablative-controlled site.
theorem run_iff (x : Input) (z : Form) (s : Span) (w : Form) :
    run x z = some (s,w) ↔ Permitted x ∧
      s = .edge ∧ z = "Ina".toList ∧ w = x.pre ++ "āsīna".toList := by
  have sh : PronounChanges.seat (verbal x "Ina".toList) = true ↔ x.sense = .sit := by
    rw [PronounChanges.exactSeat.iff_spec]
    exact ⟨fun h => h.1,fun h => ⟨h,rfl,rfl⟩⟩
  unfold run
  by_cases h : LastTone.substitute x.event = true
  · obtain ⟨p,q⟩ := (LastTone.substitute_iff _).mp h
    rw [if_pos h,Option.bind_eq_some]
    simp only [checked,Permitted,p,q,true_and]
    constructor
    · rintro ⟨_,⟨a,rfl,rfl⟩,e⟩
      change (if PronounChanges.seat (verbal x "Ina".toList) then _ else _) = _ at e
      split at e
      · rename_i hseat
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
        exact ⟨⟨a,sh.mp hseat⟩,rfl,rfl,by simp [verbal,host,vowel]⟩
      · contradiction
    · rintro ⟨⟨a,r⟩,rfl,rfl,rfl⟩
      exact ⟨.edge,⟨a,rfl,rfl⟩,by simp only [sh,r,if_true]; simp [verbal,host,vowel]⟩
  · rw [if_neg h]
    apply iff_of_false (by simp)
    exact fun k => h ((LastTone.substitute_iff _).mpr ⟨k.1.1,k.1.2.1⟩)

private def demo : Input :=
  ⟨{time := ⟨10,7,5,⟨9,some 3⟩,[]⟩,actor := 3,act := 8,target := .agrees 3 .second},
   [],.sit,[1,2],1,2⟩

example :
    run demo "Ina".toList = some (.edge,"āsīna".toList) ∧
    run demo ['I'] = none ∧ run demo "AnI".toList = none ∧
    run {demo with sense := .other} "Ina".toList = none ∧
    run {demo with units := [1,8,2]} "Ina".toList = none ∧
    run {demo with event := {demo.event with time := {demo.event.time with now := 13}}}
      "Ina".toList = none := by decide

end Sitting

/-! ## Which neighbour supplies the condition for an aṅga edit?

The following section uses the IAST spelling convention of
Certified.PronounChanges. See its readings of the Kāśikā on 7.2.85,
7.2.98 and 7.2.101, especially the intervening sup in the second.
We assume an analyzed, nonempty exponent with its current sounds
after any changes up to this step. A retained external ending is
the neighbour. In a compound or derivative we apply 2.4.71, in
the domain without a separate aluk provision. Check 1.1.63 for the
same suffix occurrence before looking through it for a condition on
the stem. The next constituent is already given. This does not license
compound formation, derivation, or any particular exponent.

The results are local proposals for the affected base, before sandhi.
Absence of a proposal does not exclude an identity reading elsewhere.
-/
namespace Visibility

open B063 (Case Count)
open PronounChanges (Noun Boundary Vibhakti Consonant Vowel Personal)
open CompoundBoundaryCase (cell number)

inductive Route where
  | external
  | compound (right : Elision.Form)
  | derivative (right : Elision.Form)
  deriving DecidableEq

structure Site where
  row : Case
  count : Count
  key : Nat
  exponent : Elision.Form
  route : Route
  substituted : Bool := false

def remove (x : Site) :=
  RootChanges.internalLuk
    ⟨.sup (cell x.row) (number x.count),
      if x.route = .external then .external else .pratipadika,.luk⟩

def evidence (x : Site) : Technical.Test :=
  ⟨⟨some (.affix x.key [] [],x.exponent),[],.named .luk⟩,.suffix [x.key],.anga,x.key⟩

def overt (x : Site) : Boundary :=
  ⟨.sup x.row x.count,x.exponent.sounds,x.substituted⟩

def following : Route → Boundary
  | .external => ⟨.endOfWord,[],false⟩
  | .compound r => ⟨.member,r.sounds,false⟩
  | .derivative r => ⟨.suffix,r.sounds,false⟩

def visible (x : Site) : Boundary :=
  if remove x then
    if Technical.prevent (evidence x) then following x.route
    else {overt x with sounds := []}
  else overt x

-- connects: Panini.Certified.RootChanges | Panini.Certified.Technical | Visibility.visible_eq | Expose the next constituent for an aṅga operation only after loss and suppression of the same intervening suffix.
theorem visible_eq (x : Site) :
    visible x = if x.route = .external then overt x else following x.route := by
  have gone : remove x = true ↔ x.route ≠ .external := by
    rw [remove,RootChanges.exactInternal.iff_spec]
    split <;> simp_all [RootChanges.internalSpec]
  have denied : Technical.prevent (evidence x) = true := by
    rw [Technical.exactBlocking.iff_spec]
    simp [Technical.blocked,Technical.evidence,Technical.whole,Technical.unheard,
      Technical.forbidden,evidence]
  simp [visible,gone,denied,ite_not]

theorem next_case (x : Site) :
    Vibhakti (visible x).kind ↔ x.route = .external := by
  rw [visible_eq]
  cases x.route <;> simp [Vibhakti,overt,following]

theorem next_noncase (x : Site) :
    (visible x).kind = .suffix ∨ (visible x).kind = .member ↔ x.route ≠ .external := by
  rw [visible_eq]
  cases x.route <;> simp [overt,following]

def front (x : Site) (pre : Form) (p : Personal) (z : Form) :=
  PronounChanges.outside ⟨pre,p,visible x,z⟩

-- connects: Panini.Certified.RootChanges | Panini.Certified.PronounChanges | Visibility.front_iff | Reveal the following member or non-case affix by internal luk to select tva or ma by referential number.
theorem front_iff (x : Site) (pre : Form) (p : Personal) (z : Form) :
    front x pre p z = true ↔
      p.reference = .sg ∧ x.route ≠ .external ∧
        ((p.person = some .hearer ∧ z = pre ++ "tva".toList ++ p.middle ++ ['a','d']) ∨
         (p.person = some .speaker ∧ z = pre ++ "ma".toList ++ p.middle ++ ['a','d'])) := by
  simp only [front,PronounChanges.exactOutside.iff_spec,PronounChanges.outsideSpec,
    next_noncase,PronounChanges.Front,PronounChanges.Result,List.append_assoc]

def names (x : Site) (pre : Form) (m : Noun) : List Form :=
  (["rā","jarā","jara","jaras"].map fun s => pre ++ s.toList).filter fun z =>
    let q : PronounChanges.Query Noun := ⟨pre,m,visible x,z⟩
    PronounChanges.wealth q || PronounChanges.age q

def NominalResult (x : Site) (pre : Form) (m : Noun) (z : Form) :=
  x.route = .external ∧
  ((x.exponent.first ∉ PronounChanges.vowels ∧ m.lexeme = .wealth ∧ z = pre ++ "rā".toList) ∨
   (x.exponent.first ∈ PronounChanges.vowels ∧
    ((m.lexeme = .jara ∧ (z = pre ++ "jarā".toList ∨ z = pre ++ "jaras".toList)) ∨
     (m.lexeme = .shortenedJara ∧ (z = pre ++ "jara".toList ∨ z = pre ++ "jaras".toList)))))

-- connects: Panini.Certified.Technical | Panini.Certified.PronounChanges | Visibility.names_iff | Opposite onset conditions on the live case ending select rā or both variants of jarā, even with a compound prefix.
theorem names_iff (x : Site) (pre : Form) (m : Noun) (z : Form) :
    z ∈ names x pre m ↔ NominalResult x pre m z := by
  simp only [names,List.mem_filter,Bool.or_eq_true,PronounChanges.exactWealth.iff_spec,
    PronounChanges.exactAge.iff_spec,PronounChanges.wealthSpec,PronounChanges.ageSpec,
    next_case,PronounChanges.Result,NominalResult]
  by_cases h : x.route = .external
  · simp [visible_eq,h,overt,Elision.Form.sounds,Consonant,Vowel]
    rw [and_left_comm,and_iff_right_of_imp]
    rintro (⟨_,_,rfl⟩ | ⟨_,⟨_,rfl | rfl⟩ | ⟨_,rfl | rfl⟩⟩) <;> simp
  · simp [h]

private def genitive : Site := ⟨.gen,.sg,6,⟨.a,[.s]⟩,.compound ⟨.p,[.u,.t,.r,.a]⟩,false⟩
private def member : Personal := ⟨some .hearer,[],.sg,.ordinary⟩

example :
    front genitive [] member "tvaad".toList = true ∧
    front {genitive with route := .external} [] member "tvaad".toList = false ∧
    front genitive [] {member with reference := .du} "tvaad".toList = false ∧
    front {genitive with route := .derivative ⟨.i,[.y,.a]⟩} []
      {member with person := some .speaker} "maad".toList = true ∧
    front genitive "ati".toList {member with middle := ['a','k']} "atitvaakad".toList = true := by
  decide

private def ins : Site := ⟨.instr,.pl,3,⟨.bh,[.i,.s]⟩,.external,false⟩
private def acc : Site := ⟨.acc,.sg,2,⟨.a,[.m]⟩,.external,true⟩
private def noun (n : PronounChanges.Nominal) : Noun := ⟨n,.feminine,.feminine⟩

example :
    names ins [] (noun .wealth) = ["rā".toList] ∧
    names acc [] (noun .wealth) = [] ∧
    names ins [] (noun .jara) = [] ∧
    names acc [] (noun .jara) = ["jarā".toList,"jaras".toList] ∧
    names acc "ati".toList (noun .shortenedJara) = ["atijara".toList,"atijaras".toList] ∧
    names genitive [] (noun .jara) = [] ∧
    names genitive [] (noun .wealth) = [] := by decide

end Visibility

end Panini.Whole.PronounBoundary
