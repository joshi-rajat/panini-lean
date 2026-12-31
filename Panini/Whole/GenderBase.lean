import Panini.Whole.Residence
import Panini.Whole.DyeCalendar
import Panini.Whole.VrddhiStem
import Panini.Whole.AgeStem
import Panini.Whole.ColorStem
import Panini.Whole.Nominal
import Panini.Certified.CompoundLimits
import Panini.Certified.WordJoins
import Panini.Certified.WordIdentity
import Panini.Certified.Quantity

/-!
# The same aṇ and ṅīp, two different first members

Kāśikā 6.3.39, Puṣpā text, from sraughnībhāryaḥ to the answer to
arakta-vikāre kim. This text reads bṛhatikā with b throughout.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
Nyāsa identifies the two geographical derivatives under 4.3.53 and
the dye under 4.2.1, all with aṇ, and takes ñ, ṇ and k as internal
indicators. It specifies 4.1.15 for the feminine.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.39.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.53.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.1.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.15.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.117.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
The general proposal, bahuvrīhi, shortening and direct case:
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.34.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.24.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.48.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.46.htm

Residence and DyeCalendar end at marked suffixes. Here the ṇ lost in
making their stems also controls a later prohibition. The survival of
the first ī is independent of the shortening of the rightmost ā.
No body-part, possessive matup, degree or repetition case is used.

Scope: three ordinary non-name adjectives in these fixed pairings.
The binary inner paraphrase has occurrences 1 and 2, with 1 governed
by the given case and linked to 2. Lists of people present and colour
histories are lexical facts, and masculine attestations carry a sense
key. Both inner adjective and following noun are feminine nominatives
in the outer group, with ordinary internal suP loss. Only the joined
genitive reading and a singular masculine owner at pause are sought.
Assume ordinary bha, single principal aṇ with no exceptional placement,
no independent strī competitor beyond AgeStem, and a final strī
formative in each right member. Its own lexical formation is given.
Exclude other taddhita readings (including material), other vetoes,
samāsānta, special sandhi, pitch and external context.
-/

namespace Panini.Whole.GenderBase

open Certified
open FeminineDerivations

inductive Town where
  | srughna | mathura
  deriving DecidableEq

inductive Basis where
  | place (town : Town)
  | dye
  deriving DecidableEq

def Basis.text : Basis → String
  | .place .srughna => "srughna"
  | .place .mathura => "mathurā"
  | .dye => "kaṣāya"

def Basis.sounds : Basis → List Char
  | .place .srughna => "sruGna".toList
  | .place .mathura => "maTurA".toList
  | .dye => "kazAya".toList

def Basis.front : Basis → String
  | .place .srughna => "sraughn"
  | .place .mathura => "māthur"
  | .dye => "kāṣāy"

def Basis.right : Basis → String
  | .place _ => "bhāryā"
  | .dye => "bṛhatikā"

inductive Account where
  | atTown (t : Town) (role : OriginSense.Vibhakti) (present : List Nat)
  | stained (cell : Fin 21) (facts : Associations.Dye)

def Account.base : Account → Basis
  | .atTown t _ _ => .place t
  | .stained _ _ => .dye

def region (t : Town) (v : OriginSense.Vibhakti) : Residence.Input :=
  {site := {stem := (Basis.place t).text, kind := .otherPlace, target := .person, role := v}}

def cloth (i : Fin 21) (d : Associations.Dye) : DyeCalendar.Request :=
  ⟨⟨⟨1,Basis.dye.text,.sup i⟩,2,[1,2],[(1,2)]⟩,Basis.dye.right,.dye d⟩

def licence (r : Nat) : Account → Bool
  | .atTown t v people =>
    people.contains r && (Residence.grammar.outputs (region t v)).contains
      (.attach 1 (Basis.place t).text .«aṇ»)
  | .stained i d =>
    (DyeCalendar.derive.outputs (cloth i d)).contains (1,⟨Basis.dye.text,"aṇ",.live⟩)

def Ground (r : Nat) : Account → Prop
  | .atTown _ v people => r ∈ people ∧ v = .loc
  | .stained i d => 6 ≤ i.val ∧ i.val < 9 ∧ d.contribution = .colourant ∧
      d.before = "white" ∧ d.after ≠ "white"

private theorem located (t : Town) (v : OriginSense.Vibhakti) :
    RegionalSense.Action.attach 1 (Basis.place t).text .«aṇ» ∈
      Residence.grammar.outputs (region t v) ↔ v = .loc := by
  constructor
  · intro h
    have scope := ((Residence.complete ..).mp h).1.1
    have e := (Residence.enter_iff _).mpr scope
    cases v <;> first | rfl | exact False.elim (Bool.false_ne_true e)
  · rintro rfl
    cases t <;> exact List.mem_cons_self

private theorem dyed (i : Fin 21) (d : Associations.Dye) :
    (1,⟨Basis.dye.text,"aṇ",.live⟩) ∈ DyeCalendar.derive.outputs (cloth i d) ↔
      Ground 0 (.stained i d) := by
  rw [DyeCalendar.complete]
  simp +decide [Ground,DyeCalendar.Selected,DyeCalendar.Ground,DyeCalendar.Specific,
    DyeCalendar.Interpretation,DyeCalendar.Request.key,DyeCalendar.Request.id,
    DyeCalendar.requiredCase,DyeCalendar.Treatment,DyeCalendar.LossSite,
    DyeCalendar.ordinaryMode,Associations.Related,Associations.ColourSuffix,
    Associations.dyeing,cloth,Basis.text,and_assoc]

-- connects: Panini.Whole.Residence | Panini.Whole.DyeCalendar | licence_iff | Characterize the same retained marked aṇ from two distinct case and sense histories.
theorem licence_iff (r : Nat) (a : Account) : licence r a = true ↔ Ground r a := by
  cases a with
  | atTown t v people => simp only [licence,Bool.and_eq_true,List.contains_iff_mem,located,Ground]
  | stained i d => rw [licence,List.contains_iff_mem,dyed]; rfl

/-! Grade and clip the original stem. The suffix contributes the *new*
short a. It is this vowel that is dropped in front of ṅīp. -/

abbrev Product := VrddhiStem.Product

def grade (b : Basis) := VrddhiStem.finish 1 .«aṇ» false b.sounds

def Graded (b : Basis) (p : Product) :=
  String.mk b.sounds ∈ Grammar.Phonemes.iastToSLP b.text ∧
    VrddhiStem.Realization .«aṇ» false b.sounds p

theorem graded_iff (b : Basis) (p : Product) : Graded b p ↔ p = grade b := by
  have vowel : VrddhiStem.Voiced b.sounds := by
    cases b with
    | place t =>
      cases t
      · exact ⟨'u',by decide,by decide⟩
      · exact ⟨'a',by decide,by decide⟩
    | dye => exact ⟨'a',by decide,by decide⟩
  have spelling : Grammar.Phonemes.slpToIAST? (String.mk b.sounds) = some b.text := by
    match b with
    | .place .srughna | .place .mathura | .dye => rfl
  rw [Graded,Grammar.Phonemes.conversions_agree,and_iff_right spelling]
  exact VrddhiStem.finish_iff _ _ _ _ vowel _

def printSounds (cs : List Char) := (Grammar.Phonemes.slpToIAST? (String.mk cs)).getD ""

def signs := (VrddhiStem.signs .«aṇ»).map fun m =>
  match m with
  | .nn => 'ṇ'
  | .ny => 'ñ'
  | _ => 'k'

theorem marker : signs = ['ṇ'] := by
  rw [signs,VrddhiStem.marker]
  rfl

def earlier (p : Product) : AgeStem.Input :=
  {word := printSounds (p.base ++ p.ending),school := some false,
   terminal := ⟨.suffix "aṇ" (printSounds p.ending),signs,false,p.ending == ['a']⟩}

theorem shape {b : Basis} {p : Product} (g : Graded b p) :
    printSounds p.base = b.front ∧ p.ending = ['a'] ∧ (earlier p).word = b.front ++ "a" := by
  obtain rfl := (graded_iff ..).mp g
  match b with
  | .place .srughna | .place .mathura | .dye => exact ⟨rfl,rfl,rfl⟩

def select (p : Product) := AgeStem.choose (earlier p) (AgeStem.stem (earlier p) false)

-- connects: Panini.Whole.VrddhiStem | Panini.Whole.AgeStem | priority | The realized aṇ supplies a principal suffixal a on which both ṭāp and ṅīp have grounds, and ṅīp wins.
theorem priority {b : Basis} {p : Product} (g : Graded b p) :
    AgeStem.ordinary (AgeStem.stem (earlier p) false) = true ∧ select p = some .ngip := by
  obtain ⟨_,tail,word⟩ := shape g
  let s := AgeStem.stem (earlier p) false
  have f : Feminines.Feminine s := ⟨rfl,rfl⟩
  have e : Feminines.Ends s 'a' := by
    refine ⟨b.front.toList,?_⟩
    change (earlier p).word.toList = _
    rw [word]
    rfl
  have given : Sources.gives (earlier p).terminal := by
    refine ⟨?_,rfl,.inr ⟨_,_,rfl,.inr (.inl rfl)⟩⟩
    simp [earlier,tail]
  have no : ¬ AgeStem.Exceptional s := by
    rw [← AgeStem.exceptional_iff]
    exact Bool.false_ne_true
  exact ⟨(AgeStem.ordinary_iff _).mpr ⟨f,.inr e⟩,
    (AgeStem.wins_iff ..).mpr ⟨.inl ⟨f,e,given⟩,no⟩⟩

def female (p : Product) := ColorStem.joinI (printSounds p.base) .a

theorem feminine {b : Basis} {p : Product} (g : Graded b p) :
    female p = b.front ++ "ī" := by
  simp [female,ColorStem.joinI,ColorStem.elision,(shape g).1]

/-! The same participant in the geographical record or the dye
description supplies the first member's referent. The external owner
must have a genitive link to that very participant. -/

structure Input where
  account : Account
  bearer : Nat
  head : Nat
  owner : Nat
  links : List (Nat × Nat × Batch.B023.Vibhakti)
  prior : Coordination.Record := []
  sense : Nat := 0
  masculine : List (Nat × String)

def Input.base (x : Input) := x.account.base

def group (x : Input) (p : Product) : CompoundLimits.Group :=
  ⟨[(⟨1,female p,some .nom⟩,x.bearer),(⟨2,x.base.right,some .nom⟩,x.head)],
    x.owner,x.links,x.prior⟩

def compound (x : Input) (p : Product) :=
  let q := group x p
  x.links.contains (x.bearer,x.owner,.gen) &&
    CompoundLimits.manyToOne ⟨q,.join .bahuvrihi q.ids⟩

def Possession (x : Input) :=
  x.bearer = x.head ∧ x.bearer ≠ x.owner ∧ (x.bearer,x.owner,.gen) ∈ x.links ∧
    Coordination.Residual x.prior [1,2]

theorem compound_iff (x : Input) (p : Product) :
    compound x p = true ↔ Possession x := by
  simp [compound,List.contains_iff_mem,CompoundLimits.exactExternal.iff_spec,
    CompoundLimits.ManyToOne,CompoundLimits.Internal,CompoundLimits.OtherCase,
    CompoundLimits.Group.ids,group,Coordination.Choice,Possession,and_assoc]
  constructor
  · rintro ⟨link,⟨_,ne,rfl,e,_⟩,z⟩
    exact ⟨e.symm,ne,link,z⟩
  · rintro ⟨e,ne,link,z⟩
    exact ⟨link,⟨x.bearer,ne,rfl,e.symm,.gen,link,by decide⟩,z⟩

def proposal (x : Input) (p : Product) : WordJoins.FQuery :=
  ⟨{form := female p,basis := x.sense,masculine := x.masculine,site := .member .bahuvrihi,
    next := x.base.right,firstRef := x.bearer,nextRef := x.head,nextFeminine := true},
    (earlier p).word⟩

def secondary : Account → WordJoins.Secondary
  | .atTown _ _ _ => .other
  | .stained _ _ => .dyed

def history (x : Input) (p : Product) : WordJoins.History :=
  {proposal := proposal x p,secondary := some (secondary x.account),
   marks := (earlier p).terminal.markers.map String.singleton,out := female p}

def Attested (x : Input) := (x.sense,x.base.front ++ "a") ∈ x.masculine

open WordJoins in
theorem agreement_iff {x : Input} {p : Product} (g : Graded x.base p) (c : Possession x) :
    masculine agreement (proposal x p) = true ↔ Attested x := by
  have good : x.base.right ∉ Batch.B145.priyadi := by
    cases x.base <;> simp +decide [Basis.right,Batch.B145.priyadi]
  simp [exactAgreement.iff_spec,Agreement,Equivalent,Inside,proposal,
    (shape g).2.2,good,c.1,Attested]

def Geographic : Basis → Prop
  | .place _ => True
  | .dye => False

open WordJoins in
theorem veto_iff (x : Input) (p : Product)
    (h : masculine agreement (proposal x p) = true) :
    veto vrddhi (history x p) = true ↔ Geographic x.base := by
  have restored : Restored (history x p) :=
    ⟨.inr ⟨rfl,.inl ((exactAgreement.iff_spec _).mp h)⟩,rfl⟩
  rw [exactVrddhi.iff_spec,Vrddhi,and_iff_right restored]
  cases e : x.account <;>
    simp [history,earlier,marker,show String.singleton 'ṇ' = "ṇ" from rfl,
      Input.base,e,Account.base,secondary,Geographic]

def Effective (b : Basis) : String :=
  b.front ++ match b with | .place _ => "ī" | .dye => "a"

def edit (x : Input) (p : Product) : Option String :=
  if compound x p && WordJoins.masculine WordJoins.agreement (proposal x p) then
    if WordJoins.veto WordJoins.vrddhi (history x p) then some (female p)
    else some (earlier p).word
  else none

-- connects: Panini.Certified.CompoundLimits | Panini.Certified.WordJoins | edit_iff | An actual shared nominative pair licenses the proposal. Only the non-dye history with ṇ restores the feminine first member.
theorem edit_iff {x : Input} {p : Product} (g : Graded x.base p) (s : String) :
    edit x p = some s ↔ Possession x ∧ Attested x ∧ s = Effective x.base := by
  by_cases c : Possession x
  · by_cases a : Attested x
    · have h := (agreement_iff g c).mpr a
      rw [edit,if_pos (by rw [(compound_iff x p).mpr c,h]; rfl)]
      rw [feminine g,(shape g).2.2,and_iff_right c,and_iff_right a]
      have k := veto_iff x p h
      cases e : x.base <;> rw [e,Geographic] at k
      · rw [if_pos (k.mpr trivial),Option.some.injEq]
        exact eq_comm
      · rw [if_neg k.mp,Option.some.injEq]
        exact eq_comm
    · simp [edit,compound_iff,c,agreement_iff g c,a]
  · simp [edit,compound_iff,c]

/-! The last ā belongs to the right member and the entire left spelling
is carried untouched into the final nominative. -/

def finalCheck (attached : Bool) :=
  let use : Quantity.MemberUse :=
    ⟨if attached then .compound else .other,[(.nom,[1,2])],2,[],.other⟩
  let stem : WordIdentity.Stem :=
    {stage := .stem, gender := .masc,front := [],last := ⟨.a,4⟩,
     subordinate := Quantity.nominated use, feminine := some ⟨"ṭāp",[⟨.a,2⟩],true⟩}
  WordIdentity.shortenWhen WordIdentity.minor ⟨stem,.short [⟨.a,2⟩]⟩

theorem final_iff (attached : Bool) : finalCheck attached = true ↔ attached = true := by
  simp [finalCheck,WordIdentity.exactMinor.iff_spec,WordIdentity.minorSpec,
    Quantity.exactCitation.iff_spec,Quantity.cited,WordIdentity.Shortened,
    WordIdentity.Nearest]

def finish (b : Basis) (s : String) (attached : Bool) :=
  if finalCheck attached then
    (Nominal.grammar false).outputs ⟨s ++ String.mk b.right.toList.dropLast ++ "a",.masc,.nom,1⟩
  else []

def Word (b : Basis) := Effective b ++ String.mk b.right.toList.dropLast ++ "aḥ"

-- connects: Panini.Certified.WordIdentity | Panini.Whole.Nominal | pause | A subordinate final feminine ā permits the actual surviving inner spelling to enter the short-a nominative.
theorem pause (b : Basis) :
    finish b (Effective b) true = [Word b] := by
  rw [finish,if_pos ((final_iff true).mpr rfl),Nominal.agreement]
  match b with
  | .place .srughna | .place .mathura | .dye => rfl

abbrev Trace := Product × String

def run (x : Input) : List (Trace × String) :=
  if licence x.bearer x.account then
    let p := grade x.base
    if select p == some .ngip then
      (edit x p).toList.flatMap fun s =>
        (finish x.base s (compound x p)).map fun w => ((p,s),w)
    else []
  else []

def Domain (x : Input) :=
  Ground x.bearer x.account ∧ Possession x ∧ Attested x

def Allows (x : Input) (t : Trace) (w : String) :=
  Domain x ∧ Graded x.base t.1 ∧ t.2 = Effective x.base ∧ w = Word x.base

-- connects: Panini.Whole.VrddhiStem | Panini.Certified.WordJoins | sound_complete | The same aṇ history selects the graded short-a stem, its feminine and the outcome of the compound restriction at pause.
-- connects: Panini.Whole.AgeStem | Panini.Whole.Nominal | sound_complete | Resolve the first-member feminine priority before the independent right-edge shortening and singular ending.
theorem sound_complete (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Allows x t w := by
  have g : Graded x.base (grade x.base) := (graded_iff ..).mpr rfl
  rcases t with ⟨p,s⟩
  simp only [run,(priority g).2,beq_self_eq_true,if_true,List.mem_ite_nil_right,
    licence_iff,List.mem_flatMap,Option.mem_toList,Option.mem_def,edit_iff g,
    List.mem_map,Prod.mk.injEq,Allows,Domain,graded_iff]
  constructor
  · rintro ⟨l,u,⟨c,a,rfl⟩,z,h,⟨rfl,rfl⟩,rfl⟩
    rw [(compound_iff ..).mpr c,pause,List.mem_singleton] at h
    exact ⟨⟨l,c,a⟩,rfl,rfl,h⟩
  · rintro ⟨⟨l,c,a⟩,rfl,rfl,rfl⟩
    exact ⟨l,_,⟨c,a,rfl⟩,_,by rw [(compound_iff ..).mpr c,pause]; exact List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩

theorem progress (x : Input) : Domain x ↔ ∃ t w, Allows x t w := by
  exact ⟨fun d => ⟨(grade x.base,Effective x.base),Word x.base,d,(graded_iff ..).mpr rfl,rfl,rfl⟩,
    fun ⟨_,_,d,_⟩ => d⟩

def grammar : Pass Input Trace String := ⟨Domain,Allows,run,sound_complete,progress⟩

theorem words (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Domain x ∧ w = Word x.base := by
  rw [Pass.realizes]
  exact ⟨fun ⟨_,d,_,_,e⟩ => ⟨d,e⟩,fun ⟨d,e⟩ =>
    ⟨(grade x.base,Effective x.base),d,(graded_iff ..).mpr rfl,rfl,e⟩⟩

/-- A single finite scan through the inherited analyses. There is no
recurrence on the selected stem. At most one trace reaches the pause. -/
theorem bounded (x : Input) : (run x).length ≤ 1 := by
  have g : Graded x.base (grade x.base) := (graded_iff ..).mpr rfl
  simp only [run,(priority g).2,beq_self_eq_true,if_true]
  split
  · cases e : edit x (grade x.base) with
    | none => simp
    | some s =>
      obtain ⟨c,_,rfl⟩ := (edit_iff g s).mp e
      rw [(compound_iff ..).mpr c]
      simp [pause]
  · decide

namespace Examples

def wife : Input :=
  {account := .atTown .mathura .loc [3,4],bearer := 4,head := 4,owner := 9,
   links := [(4,9,.gen)],masculine := [(0,"māthura"),(0,"sraughna")]}

def wrap : Input :=
  {wife with
    account := .stained 6 ⟨.colourant,"white","ochre"⟩
    masculine := [(0,"kāṣāya")]}

theorem cited :
    grammar.outputs wife = ["māthurībhāryaḥ"] ∧
    grammar.outputs {wife with account := .atTown .srughna .loc [4]} = ["sraughnībhāryaḥ"] ∧
    grammar.outputs wrap = ["kāṣāyabṛhatikaḥ"] := by
  exact ⟨rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {wife with account := .atTown .mathura .abl [4]} = [] ∧
    grammar.outputs {wife with account := .atTown .mathura .loc [3]} = [] ∧
    grammar.outputs {wrap with account := .stained 6 ⟨.worker,"white","ochre"⟩} = [] ∧
    grammar.outputs {wrap with account := .stained 6 ⟨.colourant,"white","white"⟩} = [] ∧
    grammar.outputs {wrap with account := .stained 9 ⟨.colourant,"white","ochre"⟩} = [] ∧
    grammar.outputs {wrap with sense := 1} = [] ∧
    grammar.outputs {wife with head := 2} = [] ∧
    grammar.outputs {wrap with prior := [(.tatpurusa,[1,2])]} = [] ∧
    "māthurabhāryaḥ" ∉ grammar.outputs wife ∧
    "kāṣāyībṛhatikaḥ" ∉ grammar.outputs wrap := by
  rw [cited.1,cited.2.2]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,by decide⟩

end Examples
end Panini.Whole.GenderBase
