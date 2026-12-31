import Panini.Whole.ObjectsFromEvents
import Panini.Whole.Promotion
import Panini.Whole.MakeKrt
import Panini.Whole.GenderJoin
import Panini.Whole.ObliqueGrade
import Panini.Whole.Address
import Panini.Derivation.VerbalCompound

/-!
# The woman or the line on her palm as an outer locus

Kāśikā 3.2.52 gives patighnī of a woman bearing the sign. Nyāsa
explains k and ṭ separately, Tattvabodhinī explains the figurative han.
In Kāśikā 3.2.53 patighnī modifies pāṇirekhā, the line itself. There
is no test that the line *bears* a second sign. Use the first reading
of 52 and the inanimate application of 53, not the alternative at 52.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.52.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.53.htm

The figurative action is supplied as a semantic analysis. In this window
neither candidate seeks the result. We apply the result comparison of
1.4.50 *within the represented action*, not as a claim that an omen
causes death or that the commentators specify this kāraka derivation.
The references describe ordinary intended goals of the same use of han.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.50.htm

VerbalCompound.feminine_spouse checks the nominative on supplied actor
classes. HanCompounds recovers analyses from the primary stem. Here both
analyses can be live at once. We start from an affected participant,
resolve the mark's bearer and its referent, keep the removed ṭ against
ordinary ṭāp and use the resultant feminine in a second event.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.15.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm

The second event supplies support edges and prior expressions. Only a
retained adhikaraṇa enters this fragment. If expressed, only intrinsic
content remains in the noun. Otherwise the same referent requires ṅi.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.45.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.36.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.46.htm

Nyāsa 7.3.116 explains the priority of āṭ over nuṭ at substituted ām.
We use āṭ on the original ṅit slot, one ā in contact with ām and
then yaṇ. We do not reinterpret the substitute as genitive plural.
The locative patighnyām is a prediction on the kumāryām pattern.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.3.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.112.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.116.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.90.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm

Scope is one lexical pati (husband), bare han, two feminine referents,
an ordinary nonfinite compound with the inner ending lost, principal
final kṛt, bha before ī, no iyaṅ alternation, singular and ordinary
speech. Stable discourse IDs, analyzed effects, control, marriage and
sign records are supplied. The two candidate construals may coexist.
No other objects, wishes, past readings, ordinary aṇ words, promoted
object inflection, agreement on a second word, accent or external sandhi.
An empty result rejects only these two histories as outer loci.
-/

namespace Panini.Whole.OmenKrt

open Batch Certified Derivation
open CaseAssignment (Unexpressed)
open B063 (Case)
open B008 (Phone oral)
open VerbalCompound (Path)

inductive Head where
  | woman | line
  deriving DecidableEq, Repr

structure Input where
  woman : Nat
  line : Nat
  husband : Nat
  han : B015.Scene
  effects : Nat → List (Nat × Nat)
  usual : List Relations.Reference
  spouses : List (Nat × Nat)
  bears : List (Nat × Nat)
  forecasts : List (Nat × Nat)
  outer : B015.Scene
  predicate : Nat
  root : Relations.Lexeme := .other
  preverbs : List String := []
  expressed : List CaseAssignment.Expression := []

def token (x : Input) : Head → Nat
  | .woman => x.woman
  | .line => x.line

def action (x : Input) (r : Head) : ObjectsFromEvents.Action :=
  {scene := x.han, target := x.husband,
   grounds := .effects .other (token x r) (fun _ _ => 0) (x.effects (token x r)) x.usual}

def Patient (x : Input) (r : Head) :=
  (token x r,x.husband) ∈ x.han.controls ∧ x.husband ∈ x.han.participants ∧
  Relations.Principal x.han (token x r) ∧
  ObjectsFromEvents.Mimics x.husband (x.effects (token x r)) x.usual

def dependent (x : Input) (r : Head) :=
  x.han.controls.contains (token x r,x.husband) && ObjectsFromEvents.offered (action x r)

theorem patient_iff (x : Input) (r : Head) : dependent x r = true ↔ Patient x r := by
  simp [dependent,ObjectsFromEvents.offered_iff,ObjectsFromEvents.Supported,action,Patient]

def Sign (x : Input) :=
  (x.woman,x.line) ∈ x.bears ∧ (x.line,x.husband) ∈ x.forecasts

def sign (x : Input) :=
  x.bears.contains (x.woman,x.line) && x.forecasts.contains (x.line,x.husband)

def frame (x : Input) (r : Head) : AgentNouns.Frame :=
  {base := .root "han", last := "n", word := "pati"
   link := if dependent x r then .object else .otherSup
   traits := match r with
     | .woman => if sign x then [.human,.deathMark] else [.human]
     | .line => []}

def special (x : Input) (r : Head) :=
  let q := AgentNouns.attach (frame x r) "ṭak"
  AgentNouns.omen q || KrtQualifications.nonhuman q

def ordinary (x : Input) (r : Head) :=
  KrtQualifications.objectAn (AgentNouns.attach (frame x r) "aṇ")

def Grounds (x : Input) (r : Head) :=
  Patient x r ∧ (r = .woman → Sign x)

-- connects: Panini.Whole.ObjectsFromEvents | Panini.Certified.AgentNouns | grant_iff | A result matching an independent reference goal supplies the pati object for the human sign test.
-- connects: Panini.Certified.AgentNouns | Panini.Certified.KrtQualifications | grant_iff | A mark concerning a different person cannot license the woman. The line's own nonhuman agency needs no further mark.
theorem grant_iff (x : Input) (r : Head) :
    special x r = true ↔ Grounds x r := by
  have hs : sign x = true ↔ Sign x := by simp [sign,Sign]
  simp only [special,Bool.or_eq_true,AgentNouns.exactOmen.iff_spec,
    KrtQualifications.exactNonhuman.iff_spec,AgentNouns.OmenSpec,
    KrtQualifications.Nonhuman,MakeKrt.takes,and_true]
  cases r <;> by_cases h : Sign x <;>
    simp [AgentNouns.attach,AgentNouns.Object,AgentNouns.Plain,frame,Grounds,hs,h,patient_iff]

def primary (x : Input) (r : Head) : Option Path :=
  if special x r then some .tak else if ordinary x r then some .an else none

-- connects: Panini.Certified.KrtQualifications | Panini.Whole.MakeKrt | priority | The ordinary object proposal is present on every successful reading but survives only outside the two special histories.
theorem priority (x : Input) (r : Head) :
    (ordinary x r = true ↔ Patient x r) ∧
    (primary x r = some .tak ↔ Grounds x r) ∧
    (primary x r = some .an ↔ Patient x r ∧ r = .woman ∧ ¬ Sign x) := by
  have an : ordinary x r = true ↔ Patient x r := by
    rw [ordinary,KrtQualifications.exactObjectAn.iff_spec,KrtQualifications.ObjectAn]
    simp only [MakeKrt.takes,and_true]
    simp [AgentNouns.attach,frame,patient_iff]
  refine ⟨an,?_,?_⟩
  · simp [primary,grant_iff]
  · by_cases g : Patient x r
    · cases r <;> by_cases s : Sign x <;> simp [primary,an,grant_iff,Grounds,g,s]
    · simp [primary,an,grant_iff,Grounds,g]

/-! Preserve the actual technical ending, before loss of its two markers. -/

def teaching : Path → List Phone
  | .tak => [AgeStem.ttSound,oral .a,.c (.stop .velar .voiceless)]
  | .an => MakeKrt.citation .an
  | _ => []

def support (p : Path) : AgeStem.Input :=
  let raw := teaching p
  let events := Markers.parse (.affix false false) raw
  {word := "pati" ++ VerbalCompound.iast (VerbalCompound.member p)
   terminal := ⟨.suffix (Markers.spell raw) (Markers.spell (Markers.audible events)),
     (Markers.spell (Markers.deleted events)).toList,false,true⟩
   school := some false}

def choose (m : AgeStem.Input) := AgeStem.choose m (AgeStem.stem m false)

-- connects: Panini.Derivation.Markers | Panini.Whole.AgeStem | retained | Both markers disappear. Keeping the history of ṭ alone distinguishes the stronger ṅīp proposal from ṭāp on the same audible short a.
theorem retained :
    let m := support .tak
    m.terminal.markers = ['ṭ','k'] ∧
    AgeStem.ordinary (AgeStem.stem m false) = true ∧
    choose m = some .ngip ∧
    choose {m with terminal := {m.terminal with markers := ['k']}} = some .tap ∧
    Markers.source (Markers.parse (.affix false false) (teaching .tak)) = teaching .tak ∧
    Markers.audible (Markers.parse (.affix false false) (teaching .tak)) = [oral .a] := by
  let m := support .tak
  let s := AgeStem.stem m false
  have ordinaryA : AgeStem.ordinary s = true :=
    (AgeStem.ordinary_iff s).mpr ⟨⟨rfl,rfl⟩,.inr ⟨"patighn".toList,rfl⟩⟩
  have strongA : AgeStem.strong m s = true :=
    (AgeStem.strong_iff m s).mpr (.inl ⟨⟨rfl,rfl⟩,⟨"patighn".toList,rfl⟩,
      (FeminineDerivations.Sources.counts_iff _).mp rfl⟩)
  have no : AgeStem.exceptional s = false := rfl
  have log := Markers.accounting (.affix false false) (teaching .tak)
  refine ⟨rfl,ordinaryA,?_,rfl,log.1,log.2.1⟩
  change AgeStem.choose m s = _
  rw [AgeStem.choose,no,strongA]
  rfl

def feminine (p : Path) : Option String := do
  let m := support p
  let k ← choose m
  let o := (AgeStem.write (m.word,k)).2
  if o.2 = [(.ngip,[oral .ii])] && o.1.toList.getLast? == some 'a' then
    return ColorStem.joinI (o.1.dropRight 1) .a
  else none

-- connects: Panini.Derivation.VerbalCompound | Panini.Whole.ColorStem | stem | The kit loss produces ghna. After the feminine override its a disappears before the emitted ī.
theorem stem : feminine .tak = some "patighnī" := by
  have h : (support .tak).word = "patighna" := by
    change "pati" ++ VerbalCompound.iast (VerbalCompound.member .tak) = _
    rw [VerbalCompound.regular_and_artisan.2.1]
    rfl
  simp only [feminine,retained.2.2.1,Option.bind_eq_bind,Option.bind_some,
    AgeStem.boundary,h]
  change some (ColorStem.joinI "patighn" .a) = _
  simp [ColorStem.joinI,ColorStem.elision]

/-! The selected head is the focus in the second event as well. -/

def event (x : Input) (r : Head) : Promotion.Event :=
  {scene := x.outer, token := x.predicate, focus := token x r,
   root := x.root, preverbs := x.preverbs}

def relation (x : Input) (r : Head) : CaseAssignment.Argument :=
  ⟨⟨x.predicate,token x r,.locus⟩,x.expressed⟩

def Context (x : Input) (r : Head) :=
  x.woman ≠ x.line ∧ (x.woman,x.husband) ∈ x.spouses ∧
  Promotion.Ground (event x r) ∧ ¬ Promotion.Local (event x r)

def context (x : Input) (r : Head) :=
  x.woman != x.line && x.spouses.contains (x.woman,x.husband) &&
    Promotion.support.plan.proposes (event x r) .locus

theorem context_iff (x : Input) (r : Head) : context x r = true ↔ Context x r := by
  rw [context,Bool.and_eq_true,Promotion.support.plan.correct]
  change (_ ∧ Promotion.Ground (event x r) ∧
    ((Promotion.Local (event x r) ∧ CaseAssignment.Role.locus = .object) ∨
    (¬ Promotion.Local (event x r) ∧ CaseAssignment.Role.locus = .locus))) ↔ _
  simp [Context,and_assoc]

inductive Cell where
  | plain | place
  deriving DecidableEq, Repr

def Cell.row : Cell → Case
  | .plain => .nom
  | .place => .loc

def row (x : Input) (r : Head) : Option Cell :=
  let a := relation x r
  if Arguments.ordinary (Cases.canonical a .sg .loc) then some .place
  else if Arguments.ordinary (Cases.canonical a .sg .nom) then some .plain
  else none

def Selected (x : Input) (r : Head) (c : Cell) :=
  c = .place ↔ Unexpressed (relation x r)

-- connects: Panini.Whole.Promotion | Panini.Whole.Arguments | outer_iff | A retained locus takes its own row exactly when the expression record does not discharge this very occurrence.
theorem outer_iff (x : Input) (r : Head) (c : Cell) :
    (context x r = true ∧ row x r = some c) ↔ Context x r ∧ Selected x r c := by
  rw [context_iff]
  have check (k : Case) : Arguments.ordinary (Cases.canonical (relation x r) .sg k) = true ↔
      (Unexpressed (relation x r) ∧ k = .loc) ∨
      (¬ Unexpressed (relation x r) ∧ k = .nom) := by
    rw [Arguments.ordinary_exact,Arguments.Prescribed,Cases.reads_iff,Cases.reads_iff]
    rfl
  cases c <;> by_cases h : Unexpressed (relation x r) <;> simp [row,check,Selected,h]

abbrev Port := String × Cell

def issue (x : Input) (r : Head) : Option Port := do
  let p ← primary x r
  if p = .tak ∧ context x r = true then
    let w ← feminine p
    let c ← row x r
    return (w,c)
  else none

def Live (x : Input) (r : Head) := Grounds x r ∧ Context x r

def Issued (x : Input) (r : Head) (p : Port) :=
  Live x r ∧ p.1 = "patighnī" ∧ Selected x r p.2

theorem issue_iff (x : Input) (r : Head) (p : Port) :
    issue x r = some p ↔ Issued x r p := by
  rcases p with ⟨w,c⟩
  have key : issue x r = some (w,c) ↔
      primary x r = some .tak ∧ w = "patighnī" ∧ context x r = true ∧ row x r = some c := by
    unfold issue
    cases primary x r with
    | none => simp
    | some k =>
      by_cases hk : k = .tak
      · subst k
        cases context x r <;> cases row x r <;> simp [stem,eq_comm]
      · simp [hk]
  rw [key,(priority x r).2.1,outer_iff]
  simp [Issued,Live,and_assoc,and_left_comm,and_comm]

def roles : List Head := [.woman,.line]

def first : Pass Input Head Port where
  accepts x := ∃ r, Live x r
  allows := Issued
  run x := roles.filterMap fun r => (issue x r).map (Prod.mk r)
  checked x r p := by
    have mem : r ∈ roles := by cases r <;> decide
    simp [List.mem_filterMap,issue_iff,mem]
  progress x := by
    constructor
    · rintro ⟨r,h⟩
      by_cases g : Unexpressed (relation x r)
      · exact ⟨r,("patighnī",.place),h,rfl,iff_of_true rfl g⟩
      · exact ⟨r,("patighnī",.plain),h,rfl,iff_of_false (by decide) g⟩
    · rintro ⟨r,_,h,_⟩
      exact ⟨r,h⟩

/-! The port carries the actual post-elision word and the row of the
outer argument. The following operation works for every ordinary
ṅīp stem in this window, independently of the length of its front. -/

def loss : LexicalChanges.LossSite :=
  ⟨[],.ii,.ngi,.su,false,.p .s,[],[.ii]⟩

def site (w : String) (s : ObliqueGrade.Suffix) (e : VowelStrength.Edit) :
    VowelStrength.Query :=
  {last := .ii, ending := match s with | .ngi => .sg .ngi | .nge => .sg .other
   classOfStem := if GenderJoin.nadi w then .nadi else .neither
   gender := .feminine, proposed := e, right := [s.body.radical]
   markers := if Bases.ngit (.sup s.index) then [.«ṅ»] else []}

open VowelStrength in
-- connects: Panini.Whole.GenderJoin | Panini.Certified.VowelStrength | edits | The derived long ī gives obligatory nadī on the assumed paradigm. Ṅe and ṅi both take āṭ, but only ṅi can supply the long ām contact.
theorem edits (b : String) (s : ObliqueGrade.Suffix) :
    augmentNadi (site (b ++ "ī") s (prepose .atLong)) = true ∧
    (locAm (site (b ++ "ī") s (replace .amLong)) = true ↔ s = .ngi) := by
  rw [exactNadi.iff_spec,exactLocAm.iff_spec]
  have m : Bases.ngit (.sup s.index) = true :=
    (Bases.ngit_iff _).mpr (ObliqueGrade.marked s)
  simp only [nadiSpec,locAmSpec,NgitSup,site,m,GenderJoin.nadiI,if_true]
  cases s <;> simp [Nadi,Optionally,Sup,prepose,replace]

def merge : Sandhi.Augment := ⟨⟨Sandhi.aa,Sandhi.aa,true,[Sandhi.aa]⟩,.augmentAt⟩
def contact : ObliqueGrade.Edge := ⟨.ii,.aa,[.p .m]⟩

def localWord (w : String) (s : ObliqueGrade.Suffix) : Option String := do
  guard (VowelStrength.locAm (site w s (VowelStrength.replace .amLong)))
  guard (VowelStrength.augmentNadi (site w s (VowelStrength.prepose .atLong)))
  guard (Sandhi.augment merge)
  guard (Sandhi.beforeVowel Sandhi.yan (ObliqueGrade.window contact))
  return String.mk w.toList.dropLast ++ ObliqueGrade.spell contact

-- connects: Panini.Certified.Sandhi | Panini.Whole.ObliqueGrade | contact_iff | The surviving ā after the augment interacts with the long stem vowel. The m is preserved outside the two contacts.
theorem contact_iff (b : String) (s : ObliqueGrade.Suffix) :
    localWord (b ++ "ī") s = if s = .ngi then some (b ++ "yām") else none := by
  have pair : Sandhi.augment merge = true :=
    (Sandhi.exactAt.iff_spec _).mpr ⟨rfl,rfl,rfl,.a,rfl,.head _⟩
  have glide : Sandhi.beforeVowel Sandhi.yan (ObliqueGrade.window contact) = true :=
    (Sandhi.exactGlide.iff_spec _).mpr ⟨rfl,.inr (.inl (.head _)),.i,_,rfl,.head _,rfl⟩
  have cut : String.mk (b ++ "ī").toList.dropLast = b := by
    change String.mk (b.toList ++ ['ī']).dropLast = b
    rw [List.dropLast_concat]
    rfl
  have endWord : ObliqueGrade.spell contact = "yām" :=
    ObliqueGrade.spelled .i .ngi .nadi
  simp [localWord,guard,(edits b s).1,(edits b s).2,pair,glide,cut,endWord]
  split <;> rfl

def finish (p : Port) : Option (String × String) := do
  let (w,c) := p
  guard (w.toList.getLast? = some 'ī')
  let a := B063.sup c.row .sg
  guard (Feminines.inflect ⟨.ngip,w,c.row,.sg,w,a⟩)
  match c with
  | .plain =>
    guard (Address.strip a && LexicalChanges.loss68 loss)
    return (a,w)
  | .place =>
    let s ← ObliqueGrade.parse a
    let v ← localWord w s
    return (a,v)

def form (b : String) : Cell → String
  | .plain => b ++ "ī"
  | .place => b ++ "yām"

-- connects: Panini.Whole.Address | Panini.Whole.ObliqueGrade | after_ngip | Read the suffix actually issued on the feminine stem. Singleton s disappears, while parsed ṅi drives the two vowel contacts.
theorem after_ngip (b : String) (c : Cell) :
    finish (b ++ "ī",c) = some (B063.sup c.row .sg,form b c) := by
  have lastV : (b ++ "ī").toList.getLast? = some 'ī' :=
    List.getLast?_eq_some_iff.mpr ⟨b.toList,rfl⟩
  have sup : Feminines.inflect
      ⟨.ngip,b ++ "ī",c.row,.sg,b ++ "ī",B063.sup c.row .sg⟩ = true :=
    (Feminines.exactSup.iff_spec _).mpr ⟨.inr (.inl (.inl rfl)),rfl⟩
  have gone : LexicalChanges.loss68 loss = true :=
    (LexicalChanges.exactEnding.iff_spec _).mpr
      ⟨.inl ⟨rfl,.inr (.inl ⟨rfl,rfl⟩)⟩,rfl,rfl,rfl⟩
  have parsed : ObliqueGrade.parse (B063.sup .loc .sg) = some .ngi :=
    (ObliqueGrade.parsed _ _).mpr rfl
  simp only [finish,guard,lastV,sup,if_true,pure_bind]
  cases c with
  | plain => simp [Cell.row,guard,Address.stripped,gone,form]
  | place => simp [Cell.row,parsed,contact_iff,form]

def Ends (p : Port) := ∃ b : String, p.1 = b ++ "ī"
def Written (p : Port) (a w : String) :=
  ∃ b : String, p.1 = b ++ "ī" ∧ a = B063.sup p.2.row .sg ∧ w = form b p.2

theorem finish_iff (p : Port) (a w : String) :
    finish p = some (a,w) ↔ Written p a w := by
  rcases p with ⟨u,c⟩
  constructor
  · intro h
    have ok : u.toList.getLast? = some 'ī' := by
      apply Classical.byContradiction
      intro e
      change u.data.getLast? ≠ some 'ī' at e
      simp [finish,guard,e,show (failure : Option Unit) = none from rfl] at h
    obtain ⟨pre,hp⟩ := List.getLast?_eq_some_iff.mp ok
    have e : u = String.mk pre ++ "ī" := congrArg String.mk hp
    rw [e,after_ngip,Option.some.injEq,Prod.mk.injEq] at h
    exact ⟨_,e,h.1.symm,h.2.symm⟩
  · rintro ⟨b,e,rfl,rfl⟩
    change u = b ++ "ī" at e
    subst u
    exact after_ngip b c

def second : Pass Port String String where
  accepts := Ends
  allows := Written
  run p := (finish p).toList
  checked p a w := by simp [Option.mem_def,finish_iff]
  progress p := by
    constructor
    · rintro ⟨b,h⟩
      exact ⟨_,_,b,h,rfl,rfl⟩
    · rintro ⟨_,_,b,h,_⟩
      exact ⟨b,h⟩

theorem feeds : first.Feeds second := by
  rintro x r p ⟨_,h,_⟩
  exact ⟨"patighn",h⟩

def grammar := first.chain second feeds

theorem continues {x r p} (h : (r,p) ∈ first.run x) :
    ∃ a w, ((r,p,a),w) ∈ grammar.run x := first.continues second feeds h

theorem progress (x : Input) : grammar.run x ≠ [] ↔ ∃ r, Live x r :=
  (grammar.productive x).symm

/-- The evidence specifies the role, intermediate, affix and complete
word without consulting any search, marker or edit algorithm. -/
def Evidence (x : Input) (r : Head) (p : Port) (a w : String) :=
  Live x r ∧
    ((Unexpressed (relation x r) ∧ p = ("patighnī",.place) ∧ a = "ṅi" ∧ w = "patighnyām") ∨
    (¬ Unexpressed (relation x r) ∧ p = ("patighnī",.plain) ∧ a = "su" ∧ w = "patighnī"))

-- connects: Panini.Certified.AgentNouns | Panini.Certified.KrtQualifications | sound_complete | Both bearer and nonhuman derivations reach exactly their licensed case histories.
-- connects: Panini.Whole.ObjectsFromEvents | Panini.Whole.Promotion | sound_complete | The target of the inner result and the possible outer locus belong to different predicates, tied through the actual agent.
-- connects: Panini.Whole.AgeStem | Panini.Certified.VowelStrength | sound_complete | The principal ṭ marker survives in the history until ṅīp, whose long vowel can now trigger locative ām.
theorem sound_complete (x : Input) (r : Head) (p : Port) (a w : String) :
    ((r,p,a),w) ∈ grammar.run x ↔ Evidence x r p a w := by
  rw [grammar.checked]
  change Issued x r p ∧ Written p a w ↔ _
  rcases p with ⟨u,c⟩
  by_cases h : u = "patighnī"
  · subst u
    rw [← finish_iff,show ("patighnī",c) = ("patighn" ++ "ī",c) from rfl,after_ngip]
    cases c <;> by_cases k : Unexpressed (relation x r) <;>
      simp [Issued,Selected,Evidence,k,Cell.row,form,B063.sup,eq_comm,and_assoc]
  · simp [Issued,Evidence,h]

def Says (x : Input) (r : Head) (w : String) :=
  ∃ p a, ((r,p,a),w) ∈ grammar.run x

theorem says_iff (x : Input) (r : Head) (w : String) :
    Says x r w ↔ Live x r ∧
      ((Unexpressed (relation x r) ∧ w = "patighnyām") ∨
      (¬ Unexpressed (relation x r) ∧ w = "patighnī")) := by
  simp only [Says,sound_complete,Evidence]
  constructor
  · rintro ⟨_,_,l,⟨h,_,_,f⟩ | ⟨h,_,_,f⟩⟩
    · exact ⟨l,.inl ⟨h,f⟩⟩
    · exact ⟨l,.inr ⟨h,f⟩⟩
  · rintro ⟨l,⟨h,f⟩ | ⟨h,f⟩⟩
    · exact ⟨_,_,l,.inl ⟨h,rfl,rfl,f⟩⟩
    · exact ⟨_,_,l,.inr ⟨h,rfl,rfl,f⟩⟩

theorem words_iff (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ ∃ r, Live x r ∧
      ((Unexpressed (relation x r) ∧ w = "patighnyām") ∨
      (¬ Unexpressed (relation x r) ∧ w = "patighnī")) := by
  rw [Pass.outputs,List.mem_map]
  simp only [← says_iff]
  constructor
  · rintro ⟨⟨⟨r,p,a⟩,v⟩,h,rfl⟩
    exact ⟨r,p,a,h⟩
  · rintro ⟨r,p,a,h⟩
    exact ⟨_,h,rfl⟩

/-- The written word distinguishes the agents precisely when the outer
expression history separates them, even though their stems coincide. -/
theorem shared_iff (x : Input) :
    (∃ w, Says x .woman w ∧ Says x .line w) ↔
    Live x .woman ∧ Live x .line ∧
      (Unexpressed (relation x .woman) ↔ Unexpressed (relation x .line)) := by
  have contrast : "patighnyām" ≠ "patighnī" := by decide
  by_cases f : Unexpressed (relation x .woman) <;>
    by_cases g : Unexpressed (relation x .line) <;>
    simp [says_iff,f,g,contrast,Ne.symm contrast,and_assoc,and_left_comm,and_comm]

/-- The two finite passes examine at most two heads and one continuation
per head. Each graph, priority comparison and marker scan is finite. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 2 := by
  have h : (first.run x).length ≤ 2 :=
    List.length_filterMap_le (fun r => (issue x r).map (Prod.mk r)) roles
  suffices k : (grammar.run x).length ≤ (first.run x).length from Nat.le_trans k h
  change ((first.run x).flatMap fun (r,p) =>
    (second.run p).map fun (a,w) => ((r,p,a),w)).length ≤ _
  generalize first.run x = xs
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons pair xs ih =>
    rcases pair with ⟨r,p⟩
    have one : (second.run p).length ≤ 1 := by
      change (finish p).toList.length ≤ 1
      cases finish p <;> simp
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons] at ih ⊢
    omega

/-- With a valid inner analysis, the old nominative checks the same
word as the uninflected port. It cannot determine the outer case. -/
theorem previous (x : Input) (r : Head) (p : Port) (h : (r,p) ∈ first.run x) :
    VerbalCompound.feminineSpouse (if r = .woman then .markBearer else .nonhuman) =
      [p.1] := by
  have i : Issued x r p := (first.checked _ _ _).mp h
  rw [i.2.1,VerbalCompound.feminine_spouse]
  cases r <;> rfl

def sample : Input :=
  {woman := 1,line := 2,husband := 3,
   han := ⟨[1,2,3],[(1,3),(2,3)],[],[]⟩,
   effects := fun _ => [(3,7)],usual := [⟨[8,9],id,[(9,7)]⟩],
   spouses := [(1,3)],bears := [(1,2)],forecasts := [(2,3)],
   outer := ⟨[1,2,4],[(4,1),(4,2)],[],[(4,1),(4,2)]⟩,predicate := 10}

def discharge (id : Nat) : CaseAssignment.Expression := ⟨⟨10,id,.locus⟩,some .krt⟩

theorem overlap :
    grammar.outputs sample = ["patighnyām","patighnyām"] ∧
    grammar.outputs {sample with expressed := [discharge 1]} = ["patighnī","patighnyām"] ∧
    grammar.outputs {sample with expressed := [discharge 1,discharge 2]} =
      ["patighnī","patighnī"] := ⟨rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {sample with forecasts := [(2,8)]} = ["patighnyām"] ∧
    grammar.outputs {sample with effects := fun _ => [(3,8)]} = [] ∧
    grammar.outputs {sample with usual := [⟨[8,9],id,[(8,7)]⟩]} = [] ∧
    grammar.outputs {sample with root := .asSit,preverbs := ["adhi"]} = [] ∧
    grammar.outputs {sample with outer := {sample.outer with locations := [(4,3)]}} = [] ∧
    grammar.outputs {sample with expressed := [⟨⟨10,3,.locus⟩,some .krt⟩]} =
      ["patighnyām","patighnyām"] := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.OmenKrt
