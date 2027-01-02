import Panini.Certified.RootGrades
import Panini.Certified.VelarClass
import Panini.Certified.RootChanges
import Panini.Certified.PastStems
import Panini.Certified.PronounScope

/-!
# The two edges of the root and the intervening formative

The analyses and SLP1 conventions follow the Kāśikā readings documented in
Certified.RootGrades and Certified.VelarClass, including the first reading
of pra-vac and the Puṣpā list at 7.3.53.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/

Each function resolves proposals at one analyzed boundary. Empty menus mean
that this fragment supplies no derivation. These are local steps, with
lexical identity, homonyms and senses resolved upstream. No extrapolation
to licensing all such inputs, external junction or final inflection.
-/
namespace Panini.Whole.RootGradeOrder
open Certified RootGrades

/-- A grant at a more specific level excludes *every* lower proposal.
In particular the winning test cannot depend on which answer was queried. -/
def prefer {α : Type} (xs ys : List α) := if xs.isEmpty then ys else xs

theorem prefer_iff {α : Type} {xs ys : List α} {P Q : α → Prop}
    (a : ∀ t, t ∈ xs ↔ P t) (b : ∀ t, t ∈ ys ↔ Q t) (t : α) :
    t ∈ prefer xs ys ↔ P t ∨ (¬ ∃ u, P u) ∧ Q t := by
  have e : xs.isEmpty = true ↔ ¬ ∃ u, P u := by
    simp only [← a]
    cases xs with
    | nil => simp
    | cons u us => exact iff_of_false (by simp) (fun h => h ⟨u,.head _⟩)
  unfold prefer
  split
  · next h => simp [b,e.mp h,show ¬ P t from fun p => e.mp h ⟨t,p⟩]
  · next h => simp [a,mt e.mpr h]

/-! ## Final palatals

Read a single licensed derivative. The ordinary branch covers ghañ and ṇyat.
It sees the root before grading for the lexical prohibitions, and receives
the independently graded body for realization. For aj it also checks whether
the root survives at all, with y outside val in 2.4.56. The extraordinary
branches require no regular offer. The result of 53 includes the preceding
member. In the remaining results that member stays external, and only oka
specifies an accent index. -/
namespace Final

inductive Affix where
  | deriv (a : VelarClass.Formation)
  | nyat | ka
  deriving DecidableEq

def Affix.tag : Affix → Suffix
  | .deriv .ghan => .ghan
  | .ka => .ka
  | .nyat => .nyat
  | _ => .other

structure Input where
  body : Text
  last : Char
  graded : Text
  affix : Affix
  prior : VelarClass.Prior := .bare
  sense : Sense := .other
  designation : VelarClass.Use := .ordinary
  motion : Bool := false
  necessary : Bool := false

def root (x : Input) := String.mk (x.body ++ [x.last])

def basis (x : Input) : VelarClass.Basis :=
  ⟨root x, x.prior, match x.affix with | .deriv a => a | _ => .other⟩

def identify : String → Key
  | "Buj" => .bhuj | "ubj" => .ubj | "yaj" => .yaj | "uc" => .uc
  | "yAc" => .yac | "ruc" => .ruc | "vac" => .vac | "fc" => .rc
  | "yuj" => .yuj | _ => .other

def member : VelarClass.Prior → Prior
  | .bare => .bare | .up "pra" => .pra | .up "ni" => .ni
  | .up "anu" => .anu | _ => .different

def named (x : Input) (w : Text) : Named :=
  ⟨identify (root x), member x.prior, x.affix.tag, x.sense, w⟩

inductive Result where
  | joined (stem : Text)
  | separate (stem : Text) (accent : Option Nat)
  deriving DecidableEq

def grant (n : Named) :=
  fixedRun n || ritualRun n || listedRun n || vacRun n || possibleRun n || foodRun n

def Grant (n : Named) :=
  HandIllness n ∨ Ritual n ∨ Listed n ∨ Vac n ∨ Possible n ∨ Food n

theorem grant_iff (n : Named) : grant n ↔ Grant n := by
  simp only [grant,Grant,Bool.or_eq_true,exactFixed.iff_spec,exactRitual.iff_spec,
    exactListed.iff_spec,exactVac.iff_spec,exactPossible.iff_spec,exactFood.iff_spec,or_assoc]

/-- An exceptional stem may require suppressing even the ordinary grade.
The two grants for pra-vac use a single candidate. -/
def propose : Key → Suffix → Text
  | .bhuj,.ghan => "Buja".toList
  | .ubj,.ghan => "ubja".toList
  | .yaj,.ghan => "yAja".toList
  | .yaj,.nyat => "yAjya".toList
  | .yac,.nyat => "yAcya".toList
  | .ruc,.nyat => "rocya".toList
  | .vac,.nyat => "vAcya".toList
  | .rc,.nyat => "arcya".toList
  | .yuj,.nyat => "yojya".toList
  | .bhuj,.nyat => "Bojya".toList
  | _,_ => []

theorem proposal (n : Named) (h : Grant n) : propose n.root n.suffix = n.result := by
  rcases h with ⟨s,⟨k,_,_,w⟩|⟨k,_,_,w⟩⟩ | ⟨k,s,_,_,w⟩ |
    ⟨s,⟨k,w⟩|⟨k,w⟩|⟨k,w⟩|⟨k,_,w⟩|⟨k,w⟩⟩ | ⟨k,_,_,s,w⟩ |
    ⟨_,k,_,s,w⟩ | ⟨k,_,_,s,w⟩ <;> rw [k,s,w] <;> rfl

def specific (x : Input) :=
  let forms := (VelarClass.stem (basis x)).toList.filter fun w =>
    VelarClass.nyanku ⟨basis x,x.designation,w⟩
  let ordinaryAccent := [propose (identify (root x)) x.affix.tag].filter fun w =>
    grant (named x w)
  let accented := [("oka".toList,1)].filter fun p => okaRun (named x p.1,p.2)
  forms.map Result.joined ++ ordinaryAccent.map (Result.separate · none) ++
    accented.map fun p => Result.separate p.1 (some p.2)

def Specific (x : Input) : Result → Prop
  | .joined w => VelarClass.Sanction ⟨basis x,x.designation,w⟩
  | .separate w none => Grant (named x w)
  | .separate w (some i) => Oka (named x w,i)

theorem specific_iff (x : Input) (t : Result) : t ∈ specific x ↔ Specific x t := by
  cases t with
  | joined w =>
    simp only [specific,List.mem_append,List.mem_map,List.mem_filter,Option.mem_toList,
      Specific,VelarClass.exactClass.iff_spec,Result.joined.injEq]
    simp only [exists_eq_right,reduceCtorEq,and_false,exists_false,or_false]
    apply and_iff_right_of_imp
    intro h
    have a := (VelarClass.exactClass.iff_spec _).mpr h
    simp only [VelarClass.nyanku,Bool.and_eq_true,beq_iff_eq] at a
    exact a.2
  | separate w accent =>
    cases accent with
    | none =>
      simp [specific,Specific,grant_iff]
      exact fun h => (proposal (named x w) h).symm
    | some i =>
      simp [specific,Specific,exactOka.iff_spec]
      exact fun h => ⟨h.2.2.1,h.2.2.2⟩

def edge (x : Input) (c : Char) : Edge :=
  ⟨x.body,x.last,x.affix.tag,x.body ++ [c]⟩

def veto (x : Input) :=
  let e := edge x x.last
  initialKuRun e || ajRun e || motionRun e x.motion || necessaryRun (e,x.necessary)

def Protected (x : Input) :=
  let e := edge x x.last
  InitialKu e ∨ AjVraj e ∨ Motion (e,x.motion) ∨ Necessary (e,x.necessary)

theorem veto_iff (x : Input) : veto x ↔ Protected x := by
  simp only [veto,Protected,Bool.or_eq_true,exactInitialKu.iff_spec,exactAj.iff_spec,
    exactMotion.iff_spec (edge x x.last,x.motion),exactNecessary.iff_spec,or_assoc]

def displaced (x : Input) :=
  RootChanges.ajGeneral
    {root := if root x == "aj" then .aj else .other,
     first := if x.affix.tag == .ghan then .ghan else .other,
     ardha := x.affix.tag.cause, edit := .vi}

theorem displaced_iff (x : Input) :
    displaced x ↔ root x = "aj" ∧ x.affix.tag = .nyat := by
  rw [displaced,RootChanges.exactAj.iff_spec]
  have h : x.affix.tag ≠ .otherGhit := by
    rcases x.affix with a | _ | _
    · cases a <;> decide
    all_goals decide
  by_cases a : root x = "aj" <;> by_cases b : x.affix.tag = .ghan <;>
    simp [RootChanges.ajSpec,a,b,cause_iff,Trigger,h]

def deliver (x : Input) (c : Char) : Result :=
  .separate (x.graded ++ [c] ++ (if x.affix.tag = .nyat then ['y','a'] else ['a'])) none

def ordinary (x : Input) :=
  let c := Batch.B173.velar x.last
  if !displaced x && velarRun (edge x c) then
    [deliver x (if veto x then x.last else c)]
  else []

def Ordinary (x : Input) (t : Result) :=
  ¬ (root x = "aj" ∧ x.affix.tag = .nyat) ∧ Trigger x.affix.tag ∧
    ((Protected x ∧ (x.last = 'c' ∨ x.last = 'j') ∧ t = deliver x x.last) ∨
     (¬ Protected x ∧ ((x.last = 'c' ∧ t = deliver x 'k') ∨
       (x.last = 'j' ∧ t = deliver x 'g'))))

theorem ordinary_iff (x : Input) (t : Result) : t ∈ ordinary x ↔ Ordinary x t := by
  have changeable : velarRun (edge x (Batch.B173.velar x.last)) ↔
      Trigger x.affix.tag ∧ (x.last = 'c' ∨ x.last = 'j') := by
    rw [exactVelar.iff_spec]
    by_cases c : x.last = 'c' <;> by_cases j : x.last = 'j' <;>
      simp [Velar,edge,c,j,Batch.B173.velar]
  have mem (b : Bool) (u : Result) :
      t ∈ (if b then [u] else []) ↔ b = true ∧ t = u := by cases b <;> simp
  simp only [ordinary,mem,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    displaced_iff,changeable,Ordinary,← veto_iff,and_assoc]
  cases veto x <;> by_cases c : x.last = 'c' <;> by_cases j : x.last = 'j' <;>
    simp [c,j,Batch.B173.velar]

def stems (x : Input) := prefer (specific x) (ordinary x)

def Derives (x : Input) (t : Result) :=
  Specific x t ∨ (¬ ∃ u, Specific x u) ∧ Ordinary x t

-- connects: Panini.Certified.VelarClass | Panini.Certified.RootGrades | Final.stems_iff | Exceptional stems can supply a missing affix environment or suppress a regular velar and its grade.
theorem stems_iff (x : Input) (t : Result) : t ∈ stems x ↔ Derives x t :=
  prefer_iff (specific_iff x) (ordinary_iff x) t

/-- In a regular derivation retention diagnoses the veto, even if the grade
changed the initial part of the stem. -/
theorem retention (x : Input) (live : ¬ (root x = "aj" ∧ x.affix.tag = .nyat))
    (tr : Trigger x.affix.tag) (stop : x.last = 'c' ∨ x.last = 'j')
    (reg : ¬ ∃ u, Specific x u) :
    deliver x x.last ∈ stems x ↔ Protected x := by
  rw [stems_iff,Derives,or_iff_right (fun h => reg ⟨_,h⟩),and_iff_right reg,
    Ordinary,and_iff_right live,and_iff_right tr]
  rcases stop with h | h <;> simp [h,deliver]

private def bhuj : Input :=
  {body := "Bu".toList,last := 'j',graded := "Bo".toList,affix := .deriv .ghan}

private def speech : Input :=
  {body := "va".toList,last := 'c',graded := "vA".toList,affix := .nyat}

private def localForm (s : String) := Result.separate s.toList none

theorem competitors :
    stems bhuj = [localForm "Boga"] ∧
    stems {bhuj with sense := .hand} = [localForm "Buja"] ∧
    stems {bhuj with affix := .nyat,sense := .edible} = [localForm "Bojya"] ∧
    stems {bhuj with affix := .nyat} = [localForm "Bogya"] ∧
    stems {speech with sense := .linguisticName} = [localForm "vAkya"] ∧
    stems {speech with prior := .up "pra",sense := .linguisticName} = [localForm "vAcya"] ∧
    stems {speech with prior := .up "pra"} = [localForm "vAcya"] ∧
    stems {speech with
      body := "yu".toList,last := 'j',graded := "yo".toList,
      prior := .up "ni",sense := .possible} = [localForm "yojya"] := by decide

theorem limits :
    let pac := {speech with body := "pa".toList,graded := "pA".toList}
    let far := {pac with affix := .deriv .ac,prior := .loc "dUra"}
    let aj := {bhuj with body := ['a'],graded := ['A']}
    stems pac = [localForm "pAkya"] ∧
    stems {pac with necessary := true} = [localForm "pAcya"] ∧
    stems far = [] ∧
    stems {far with designation := .ripeningItself} = [.joined "dUrepAka".toList] ∧
    stems aj = [localForm "Aja"] ∧ stems {aj with affix := .nyat} = [] ∧
    stems {bhuj with body := "kU".toList,graded := "kU".toList} = [localForm "kUja"] ∧
    stems {speech with body := ['u'],graded := ['u'],affix := .ka} =
      [.separate "oka".toList (some 1)] := by decide
end Final

/-! ## Which copy precedes h?

A reduced copy is already present. Only san's short a change is outstanding
on the left, with other copy operations resolved independently. The right
window and direct markers are those of the embedded root. A san copy of
an outer derivative can still change its own vowel while failing to license
gh in han. Examples use the flanks of Batch.B173.initialExamples. -/
namespace Repeated
open Batch.B126 (Phone Form)

inductive Owner where | simple | causative | outer

structure Input where
  entry : Head
  owner : Owner
  cause : Cause
  onset : Form
  vowel : Phone
  right : Text
  markers : Text := []
  left : Text := []

def source (x : Input) : Repetition :=
  match x.owner with
  | .simple => .own x.cause
  | .causative => .causative x.cause
  | .outer => .outer x.cause

def rootKey : Head → String
  | .han => "han" | .hiMotion => "hi" | .jiConquer => "ji" | .ciCollect => "ci"
  | .fromJya => "jyā" | .other _ => "other"

def copyTrial (x : Input) : RepeatedBase.Copy :=
  {trigger := if x.cause == .san then .san else .otherSuffix
   root := rootKey x.entry
   form := x.onset ++ [x.vowel],out := x.onset ++ [.p .i]}

def syllable (x : Input) :=
  let q := copyTrial x
  if RepeatedBase.sanA q then q.out else q.form

def CopyVowel (x : Input) (v : Phone) :=
  ((x.cause = .san ∧ x.vowel = .p .a) ∧ v = .p .i) ∨
  (¬ (x.cause = .san ∧ x.vowel = .p .a) ∧ v = x.vowel)

theorem syllable_iff (x : Input) (v : Phone) :
    syllable x = x.onset ++ [v] ↔ CopyVowel x v := by
  have e : RepeatedBase.sanA (copyTrial x) ↔ x.cause = .san ∧ x.vowel = .p .a := by
    rw [RepeatedBase.exactSanA.iff_spec]
    simp [RepeatedBase.SanASpec,RepeatedBase.FinalEdit,copyTrial]
  simp only [syllable,e,CopyVowel]
  split
  · next h => simp only [h,not_true_eq_false,false_and,or_false,true_and]; simp [copyTrial]; exact eq_comm
  · next h => simp only [h,not_false_eq_true,true_and,false_and,false_or]; simp [copyTrial]; exact eq_comm

def newHead (x : Input) := Batch.B173.velar x.entry.sound
def trial (x : Input) : Initial :=
  ⟨x.entry,source x,x.right,x.markers,newHead x :: x.right⟩

def compulsory (x : Input) :=
  let q := trial x
  hanRun q || copiedHanRun q || hiRun q || jiRun q

def Forced (x : Input) :=
  (x.entry = .han ∧ (x.owner = .simple ∨ 'Y' ∈ x.markers ∨
    'R' ∈ x.markers ∨ ∃ tail, x.right = 'n' :: tail)) ∨
  (x.entry = .hiMotion ∧ x.owner ≠ .outer ∧ x.cause ≠ .cang) ∨
  (x.entry = .jiConquer ∧ x.owner = .simple ∧ (x.cause = .san ∨ x.cause = .lit))

def Optional (x : Input) :=
  x.entry = .ciCollect ∧ x.owner = .simple ∧ (x.cause = .san ∨ x.cause = .lit)

theorem forced_iff (x : Input) : compulsory x ↔ Forced x := by
  simp only [compulsory,Bool.or_eq_true,exactHan.iff_spec,exactCopiedHan.iff_spec,
    exactHi.iff_spec,exactJi.iff_spec]
  cases h : x.entry <;> cases k : x.owner <;>
    simp [Han,CopiedHan,Hi,Ji,trial,Forced,source,h,k,newHead,Head.sound,Batch.B173.velar]

theorem optional_iff (x : Input) : ciRun (trial x) ↔ Optional x := by
  rw [exactCi.iff_spec]
  by_cases h : x.entry = .ciCollect <;> cases k : x.owner <;>
    simp [Ci,trial,Optional,source,h,k,newHead,Head.sound,Batch.B173.velar]

def heads (x : Input) :=
  (if compulsory x then [] else [x.entry.sound]) ++
  (if compulsory x || ciRun (trial x) then [newHead x] else [])

def Window (x : Input) (v : Phone) (c : Char) :=
  x.left ++ (x.onset ++ [v]).map VelarClass.encode ++ c :: x.right

def words (x : Input) :=
  (heads x).map fun c => x.left ++ (syllable x).map VelarClass.encode ++ c :: x.right

def Reading (x : Input) (w : Text) :=
  ∃ v, CopyVowel x v ∧
   ((¬ Forced x ∧ w = Window x v x.entry.sound) ∨
    ((Forced x ∨ Optional x) ∧ w = Window x v (newHead x)))

-- connects: Panini.Certified.RepeatedBase | Panini.Certified.RootGrades | Repeated.words_iff | The san vowel is licensed even in an outer copy that fails to change the embedded h.
theorem words_iff (x : Input) (w : Text) : w ∈ words x ↔ Reading x w := by
  obtain ⟨v,h⟩ : ∃ v, CopyVowel x v := by
    by_cases a : x.cause = .san ∧ x.vowel = .p .a
    · exact ⟨_,.inl ⟨a,rfl⟩⟩
    · exact ⟨_,.inr ⟨a,rfl⟩⟩
  have only (u : Phone) : CopyVowel x u ↔ v = u := by
    rw [← syllable_iff,(syllable_iff _ _).mpr h]
    simp
  have keep (b : Bool) (c d : Char) :
      c ∈ (if b then [] else [d]) ↔ ¬ b = true ∧ c = d := by cases b <;> simp
  have take (b : Bool) (c d : Char) :
      c ∈ (if b then [d] else []) ↔ b = true ∧ c = d := by cases b <;> simp
  simp only [Reading,only,exists_eq_left',words,List.mem_map,heads,List.mem_append,
    keep,take,Bool.or_eq_true,forced_iff,optional_iff,(syllable_iff _ _).mpr h,
    Window,or_and_right,exists_or,and_assoc,exists_and_left,exists_eq_left,eq_comm (b := w)]

private def desire : Input :=
  {entry := .han,owner := .simple,cause := .san,onset := [.p .j],vowel := .p .a,
   right := "AMsati".toList}

theorem ownership :
    words desire = ["jiGAMsati".toList] ∧
    words {desire with owner := .outer,right := "ananIyizati".toList} =
      ["jihananIyizati".toList] ∧
    words {desire with
      entry := .hiMotion,left := "pra".toList,
      vowel := .p .i,right := "Izati".toList} = ["prajiGIzati".toList] ∧
    words {desire with
      entry := .hiMotion,owner := .causative,cause := .cang,
      left := "prA".toList,vowel := .ii,right := "ayat".toList} =
      ["prAjIhayat".toList] ∧
    words {desire with
      entry := .ciCollect,onset := [.p .c],
      vowel := .p .i,right := "Izati".toList} =
      ["cicIzati".toList,"cikIzati".toList] := by decide
end Repeated

/-! ## The vowel of an attested ślu copy

Here the copy comes in before ordinary consonant reduction. Restrict
attention to the ordinary 7.4.60 path without further onset changes or
liquid adjustment. The independently resolved following base may already
have changed its consonants. Attestation checks the entire word. The
example addresses and readings are from Certified.VelarClass.citedCopies.
-/
namespace Verse
open Batch.B126 (Form Phone)
open VelarClass (Slu)

def reduce (xs : Form) : Form := xs.take 1 ++ xs.tail.filter Phone.vowel

def first (q : Slu) (r : Form) := {q.copy with out := r}
def next (q : Slu) (r w : Form) := {q with copy := {q.copy with form := r,out := w}}

def spellings (q : Slu) :=
  let r := reduce q.copy.form
  if RepeatedBase.ordinary (first q r) then VelarClass.copies (next q r []) else []

def Supports (q : Slu) (w : Form) :=
  ∃ r, RepeatedBase.OrdinarySpec (first q r) ∧ VelarClass.VedicCopy (next q r w)

theorem determined (q : Slu) (r : Form)
    (h : RepeatedBase.OrdinarySpec (first q r)) : r = reduce q.copy.form := by
  have k := (RepeatedBase.exactFirst.iff_spec _).mpr h
  simp only [RepeatedBase.ordinary,first,Bool.and_eq_true,beq_iff_eq] at k
  rw [k.2]
  cases q.copy.form <;> rfl

-- connects: Panini.Certified.RepeatedBase | Panini.Certified.VelarClass | Verse.spellings_iff | The ordinary reduced copy supplies the vowel slot whose two realizations compete for aligned evidence.
theorem spellings_iff (q : Slu) (w : Form) :
    w ∈ spellings q ↔ Supports q w := by
  have test (r : Form) : w ∈ VelarClass.copies (next q r []) ↔
      VelarClass.VedicCopy (next q r w) := by
    rw [← VelarClass.exactVedicCopy.iff_spec,VelarClass.copyRun,List.contains_iff_mem]
    rfl
  simp only [spellings]
  constructor
  · split
    · next h => exact fun a => ⟨_,(RepeatedBase.exactFirst.iff_spec _).mp h,(test _).mp a⟩
    · simp
  · rintro ⟨r,h,e⟩
    rw [← determined q r h,if_pos ((RepeatedBase.exactFirst.iff_spec _).mpr h)]
    exact (test _).mpr e

private def vac : Slu :=
  let address : VelarClass.Address := ⟨"RV 9.97.7",1,"3sg active"⟩
  let key : VelarClass.Key := ⟨address,"vac",.slu,"ti".toList⟩
  ⟨{trigger := .slu,root := "vac",form := [.p .v,.p .a,.p .c],
    base := [.p .v,.p .a,.p .k],out := []},true,address,[],key.effectiveEnding,
    [⟨key,["janimA","vivakti"]⟩]⟩

private def jan : Slu :=
  let address : VelarClass.Address := ⟨"MS 1.9.1",0,"3sg active"⟩
  let key : VelarClass.Key := ⟨address,"jan",.slu,"at".toList⟩
  let raw : Form := [.p .j,.p .a,.p .n]
  ⟨{trigger := .slu,root := "jan",form := raw,base := raw,out := []},
    true,address,[],key.effectiveEnding,[⟨key,["jajanat","indram"]⟩]⟩

theorem whole_word :
    spellings vac = [[.p .v,.p .i]] ∧
    spellings jan = [[.p .j,.p .a]] ∧
    spellings {jan with tradition := vac.tradition} = [] ∧
    spellings {vac with copy := {vac.copy with base := vac.copy.form}} = [] ∧
    spellings {vac with address := {vac.address with index := 0}} = [] ∧
    spellings {vac with tradition := []} = [] ∧
    spellings {vac with copy := {vac.copy with trigger := .lit}} = [] := by decide
end Verse

/-! ## A granted ksa and its residue

Take the general 3.1.45 path of Certified.PastStems, excluding prior
special overrides. The lexical keys here are the unmarked SLP1 names.
The effective ending is supplied after intervening operations. The luṅ
slot supplies its pada even if the audible beginning is a vowel.
-/
namespace Aorist

def pada (x : PastStems.Input) : Pada :=
  match x.next with
  | .lung .middle _ _ => .middle
  | .lung .para _ _ => .active
  | _ => .neither

def name (x : PastStems.Input) : String :=
  match x.root with | .lex r => r | _ => ""

def test (x : PastStems.Input) (c : Char) (w : Text) : Ksa :=
  ⟨name x,.ksa,pada x,c,w⟩

def residue (x : PastStems.Input) (c : Char) :=
  if PastStems.run PastStems.ksa (PastStems.trial x .ksa) then
    if ksaRun (test x c ['k','s']) then [['k','s']]
    else if ksaLukRun (test x c []) then [['k','s','a'],[]]
    else [['k','s','a']]
  else []

def OptionalLoss (x : PastStems.Input) (c : Char) :=
  (name x = "duh" ∨ name x = "dih" ∨ name x = "lih" ∨ name x = "guh") ∧
  pada x = .middle ∧ ((c ∈ ['t','T','d','D','n']) ∨ c = 'l' ∨ c = 's' ∨ c = 'v')

def Survives (x : PastStems.Input) (c : Char) (w : Text) :=
  PastStems.KsaContext x ∧
  ((Vowel c ∧ w = ['k','s']) ∨
   (¬ Vowel c ∧ (w = ['k','s','a'] ∨ OptionalLoss x c ∧ w = [])))

-- connects: Panini.Certified.PastStems | Panini.Certified.RootGrades | Aorist.residue_iff | Only an installed ksa can lose its final a or alternate with total deletion in a dental middle context.
theorem residue_iff (x : PastStems.Input) (c : Char) (w : Text) :
    w ∈ residue x c ↔ Survives x c w := by
  have ok : PastStems.run PastStems.ksa (PastStems.trial x .ksa) ↔
      PastStems.KsaContext x := by
    rw [PastStems.exactKsa.iff_spec]
    simp [PastStems.Ksa,PastStems.Gives,PastStems.StringAt,PastStems.trial,
      PastStems.execute,PastStems.shape]
  have v : ksaRun (test x c ['k','s']) ↔ Vowel c := by
    rw [exactKsa.iff_spec]
    simp [KsaLoss,test]
  have d : ksaLukRun (test x c []) ↔ OptionalLoss x c := by
    rw [exactKsaLuk.iff_spec]
    simp [KsaLuk,test,OptionalLoss]
  simp only [Survives,← ok,← v,← d,residue]
  cases PastStems.run PastStems.ksa (PastStems.trial x .ksa) <;>
    cases ksaRun (test x c ['k','s']) <;> cases ksaLukRun (test x c []) <;> simp

private def milk : PastStems.Input :=
  {root := .lex "duh",form := .vocalized [.c "d"] .u ["h"],next := .lung .middle .third .du}

theorem alternatives :
    residue milk 'A' = [['k','s']] ∧
    residue {milk with next := .lung .middle .third .sg} 't' = [['k','s','a'],[]] ∧
    residue {milk with next := .lung .para .third .sg} 't' = [['k','s','a']] ∧
    residue {milk with withIt := true} 'A' = [] ∧
    residue {milk with current := none} 'A' = [] := by decide
end Aorist

/-! ## Final vowel loss

Distinguish live spelling from Dhātupāṭha identity. We end before
leṭ augments or junction. The same pair of candidate stems suffices
for the optional and compulsory edits. -/
namespace Losses

def query (r : Labels.Root) (a : Following) (s w : Text) : Loss :=
  ⟨s,if Labels.ghu r then .ghu else .other,a,w⟩

def edit (r : Labels.Root) (a : Following) (s w : Text) :=
  ghuRun (query r a s w) || oRun (query r a s w)

def Changes (r : Labels.Root) (a : Following) (s w : Text) :=
  (PronounScope.ghuRoots r ∧ a = .vedicLet ∧
    ∃ t, s = t ++ ['A'] ∧ (w = t ∨ w = s)) ∨ (a = .shyan ∧ s = w ++ ['o'])

theorem changes_iff (r : Labels.Root) (a : Following) (s w : Text) :
    w ∈ [s,s.dropLast].filter (edit r a s) ↔ Changes r a s w := by
  have test : edit r a s w ↔ Changes r a s w := by
    rw [edit,Bool.or_eq_true,exactGhu.iff_spec,exactO.iff_spec]
    simp [query,Ghu,LossO,Changes,← PronounScope.exactGhu.iff_spec]
    apply or_congr_left
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply exists_congr
    intro t
    apply and_congr_right
    intro e
    rw [e]
  rw [List.mem_filter,test]
  apply and_iff_right_of_imp
  rintro (⟨_,_,t,e,k⟩|⟨_,e⟩)
  · simp [e] at k ⊢
    exact k.symm
  · simp [e]

def options (r : Labels.Root) (a : Following) (s : Text) :=
  prefer ([s,s.dropLast].filter (edit r a s)) [s]

-- connects: Panini.Certified.PronounScope | Panini.Certified.RootGrades | Losses.options_iff | Lexical ghu excludes dāp and daip even with ā present, while final o goes before śyan independently of that designation.
theorem options_iff (r : Labels.Root) (a : Following) (s w : Text) :
    w ∈ options r a s ↔ Changes r a s w ∨ (¬ ∃ u, Changes r a s u) ∧ w = s :=
  prefer_iff (changes_iff r a s) (fun _ => List.mem_singleton) w

theorem contrast :
    options .«ḍudāñ» .vedicLet "dadA".toList = ["dadA".toList,"dad".toList] ∧
    options .«dāp» .vedicLet "dA".toList = ["dA".toList] ∧
    options .other .shyan "So".toList = [['S']] ∧
    options .other .other "So".toList = ["So".toList] := by decide
end Losses

/-! ## A vowel after class-sign selection

Agent śap for ordinary bhvādi, śyan for divādi, śnā for kryādi, the
two signs of bhramu and klamu under 3.1.70, and non-agent yak. As in
Certified.PastStems class, sense and vacancy are grammatical analyses.
Exclude karmakartṛ, further optional signs, conjugational irregularities
and any other changes to the root. Bhramu uses the motion entry.
The projection is the sign with the stem immediately after the vowel
rules for the eight roots, the three, pūādi and mid. In particular
śyan and yak still have distinct histories despite their common ya.
The choices for klam and bhram follow Certified.PastStems.exactShineGroup
and Batch.B174.takesLength.
-/
namespace Signs

inductive Lexeme where
  | ordinary (e : Entry)
  | pu (entry : Kryadi) (front : Text) (vowel : Char)

def Lexeme.entry : Lexeme → Entry
  | .ordinary r => r
  | .pu .. => .other

def Lexeme.text : Lexeme → Text
  | .ordinary r => r.text
  | .pu _ front v => front ++ [v]

def Lexeme.key (r : Lexeme) : PastStems.Base :=
  match r.entry with
  | .klam => .lex "klamu.weary"
  | .bhram => .lex "bhramu.move"
  | _ => .lex (String.mk r.text)

structure Input where
  root : Lexeme
  group : PastStems.Class
  role : PastStems.Use := .agent
  sarva : Bool := true
  slot : Option PastStems.Marker := none
  preverbs : List String := []

def context (x : Input) : PastStems.Input :=
  {root := x.root.key,gana := x.group,meaning := x.role,preverbs := x.preverbs,
   current := x.slot,sarva := x.sarva,next := .other "ending"}

inductive Sign where | syan | sap | sna | yak
  deriving DecidableEq

def Sign.mark : Sign → PastStems.Marker
  | .syan => .syan | .sap => .sap | .sna => .sna | .yak => .yak

def Sign.marker : Sign → RootGrades.Marker
  | .syan => .shyan | .yak => .other none | _ => .other (some 'S')

def eligible (x : Input) (s : Sign) :=
  let q := PastStems.trial (context x) s.mark
  x.role != .objectAgent &&
    (PastStems.run PastStems.shineGroup q ||
     PastStems.run (PastStems.forClass .div .syan) q ||
     PastStems.run (PastStems.forClass .kri .sna) q ||
     (x.group == .bhu && PastStems.run PastStems.sap q) ||
     PastStems.run PastStems.yak q)

def Admissible (x : Input) (s : Sign) :=
  let q := PastStems.trial (context x) s.mark
  x.role ≠ .objectAgent ∧
   (PastStems.ShineGroup q ∨ PastStems.Divadi q ∨ PastStems.Kryadi q ∨
    (x.group = .bhu ∧ PastStems.Sap q) ∨ PastStems.Yak q)

theorem eligible_iff (x : Input) (s : Sign) : eligible x s ↔ Admissible x s := by
  simp only [eligible,Admissible,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    PastStems.exactShineGroup.iff_spec,PastStems.exactDivadi.iff_spec,
    PastStems.exactKryadi.iff_spec,PastStems.exactSap.iff_spec,PastStems.exactYak.iff_spec,
    or_assoc]

def mark (x : Input) (s : Sign) (w : Text) : Marked :=
  {root := x.root.entry,affix := s.marker,result := w,
   preverb := x.preverbs.getLast?.getD ""}

def puSite (x : Input) (s : Sign) (w : Text) : Pu :=
  match x.root with
  | .pu k front v => ⟨k,s.marker,front,v,w⟩
  | .ordinary _ => ⟨.other,s.marker,[],' ',w⟩

def accept (x : Input) (s : Sign) (w : Text) :=
  let q := mark x s w
  eightRun q || threeRun q || midRun q || puRun (puSite x s w)

def Modified (x : Input) (s : Sign) (w : Text) :=
  let q := mark x s w
  Eight q ∨ Three q ∨ Mid q ∨ PuShort (puSite x s w)

def stretch : Char → Char
  | 'a' => 'A' | 'i' => 'I' | c => c

def shorten : Char → Char
  | 'A' => 'a' | 'I' => 'i' | 'U' => 'u' | 'F' => 'f' | c => c

/-- All four processes together propose at most one spelling for a fixed
lexical record. In the overlap on klam the two vowel edits agree. -/
def candidate : Lexeme → Text
  | .ordinary .mid => 'm' :: (Batch.B175.guna 'i' ++ ['d'])
  | .ordinary r => r.text.map stretch
  | .pu _ front v => front ++ [shorten v]

theorem complete (x : Input) (s : Sign) (w : Text) (h : Modified x s w) :
    candidate x.root = w := by
  have byEntry (r : Entry) (e : x.root.entry = r) : x.root = .ordinary r ∨ r = .other := by
    cases k : x.root <;> simp [k,Lexeme.entry] at e ⊢
    · exact .inl e
    · exact e.symm
  rcases h with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,k,o⟩ | ⟨_,h⟩
  · rcases h with ⟨k,o⟩|⟨k,o⟩|⟨k,o⟩|⟨k,o⟩|⟨k,o⟩|⟨k,o⟩|⟨k,o⟩|⟨k,o⟩ <;>
      rcases byEntry _ k with e | e <;> first | (rw [e]; exact o.symm) | cases e
  · rcases h with ⟨k,o⟩|⟨k,o⟩|⟨k,_,o⟩ <;>
      rcases byEntry _ k with e | e <;> first | (rw [e]; exact o.symm) | cases e
  · rcases byEntry _ k with e | e
    · rw [e]; exact o.symm
    · cases e
  · cases e : x.root with
    | ordinary r => simp [puSite,e] at h
    | pu k front v =>
      simp only [puSite,e] at h
      rcases h with ⟨_,rfl,o⟩|⟨_,rfl,o⟩|⟨_,rfl,o⟩|⟨_,rfl,o⟩ <;> exact o.symm

def offers (x : Input) (s : Sign) := [candidate x.root].filter (accept x s)

theorem offers_iff (x : Input) (s : Sign) (w : Text) :
    w ∈ offers x s ↔ Modified x s w := by
  have h : accept x s w ↔ Modified x s w := by
    simp only [accept,Modified,Bool.or_eq_true,exactEight.iff_spec,exactThree.iff_spec,
      exactMid.iff_spec,exactPu.iff_spec,or_assoc]
  rw [offers,List.mem_filter,List.mem_singleton,h]
  exact and_iff_right_of_imp fun proof => (complete x s w proof).symm

def run (x : Input) : List (Sign × Text) :=
  ([Sign.syan,.sap,.sna,.yak].filter (eligible x)).flatMap fun s =>
    (prefer (offers x s) [x.root.text]).map (s,·)

def Admits (x : Input) (s : Sign) (w : Text) :=
  Admissible x s ∧ (Modified x s w ∨ (¬ ∃ u, Modified x s u) ∧ w = x.root.text)

-- connects: Panini.Certified.PastStems | Panini.Certified.RootGrades | Signs.run_iff | Class sign choices survive into the grade test, including the two grounds for lengthening klam and the distinction between śyan and yak.
theorem run_iff (x : Input) (s : Sign) (w : Text) : (s,w) ∈ run x ↔ Admits x s w := by
  have allSigns : s ∈ [Sign.syan,.sap,.sna,.yak] := by cases s <;> simp
  simp only [run,List.mem_flatMap,List.mem_filter,eligible_iff,List.mem_map,Prod.mk.injEq]
  have result : w ∈ prefer (offers x s) [x.root.text] ↔
      Modified x s w ∨ (¬ ∃ u, Modified x s u) ∧ w = x.root.text :=
    prefer_iff (offers_iff x s) (fun _ => List.mem_singleton) w
  constructor
  · rintro ⟨a,⟨_,g⟩,t,h,e,f⟩
    subst a t
    exact ⟨g,result.mp h⟩
  · rintro ⟨g,r⟩
    exact ⟨s,⟨allSigns,g⟩,w,result.mpr r,rfl,rfl⟩

def fourth (r : Entry) : Input := {root := .ordinary r,group := .div}

theorem contrasts :
    run (fourth .klam) = [(.syan,"klAm".toList),(.sap,"klAm".toList)] ∧
    run (fourth .bhram) = [(.syan,"BrAm".toList),(.sap,"Bram".toList)] ∧
    run (fourth .mid) = [(.syan,"med".toList)] ∧
    run {fourth .mid with role := .object} = [(.yak,"mid".toList)] ∧
    run {fourth .mid with slot := some .sap} = [] ∧
    run {root := .ordinary .cam,group := .bhu,preverbs := ["A"]} = [(.sap,"cAm".toList)] ∧
    run {root := .pu .strN ['s','t'] 'F',group := .kri} = [(.sna,"stf".toList)] ∧
    run {root := .pu .strN ['s','t'] 'F',group := .kri,role := .object} =
      [(.yak,"stF".toList)] := by decide

end Signs
end Panini.Whole.RootGradeOrder
