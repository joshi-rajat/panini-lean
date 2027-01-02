import Panini.Certified.CompoundSuffixes
import Panini.Certified.EndingChanges
import Panini.Certified.Bases
import Panini.Certified.StemElisions
import Panini.Certified.Associations
import Panini.Certified.Diminutives
import Panini.Certified.AccentBases
import Panini.Certified.RootGrades
import Panini.Certified.VrddhiBases

/-!
# Small extensions of a nominal expression

The starting points are the analyses of Certified.CompoundSuffixes and
Certified.Diminutives. These are local derivations. Lexical identity,
semantic relations and segmentation come from the analyst. Empty output
means no grant here, and is distinct from an unsuffixed option.

For 5.4.1–2 retain the independent loss of a before the vun operation.
Use its nasal glide to recover aka, hence a vowel-initial svādi suffix
giving bha. Only pād with that history shortens. Earlier members remain
separate IAST entries. The result records the feminine requirement
before adding a feminine suffix or joining any of the constituents.
See the Kāśikā readings of 5.4.1–2 in Certified.CompoundSuffixes,
7.1.1 in Certified.EndingChanges and 6.4.130 in Certified.StemElisions.
-/

namespace Panini.Whole.MinorExtensions
open Certified CompoundSuffixes

section Counting

def granted (x : Amount) :=
  (offerVun x).filter fun e =>
    introduce Amount.distributive ⟨x,e⟩ || introduce transfer ⟨x,e⟩

def Context (x : Amount) : Prop :=
  x.earlier ≠ [] ∧ x.numeralFirst ∧
    (x.distributive ∨ x.transaction = .penalty ∨ x.transaction = .donation)

def Paired (x : Amount) (e : Extension) :=
  (x.final = "pāda" ∧ (e = .vun (x.earlier ++ ["pād"]) true true ∨ e = .expression)) ∨
  (x.final = "śata" ∧ (e = .vun (x.earlier ++ ["śat"]) true true ∨ e = .expression))

theorem granted_iff (x : Amount) (e : Extension) :
    e ∈ granted x ↔ Context x ∧ Paired x e := by
  have paired : Paired x e → e ∈ offerVun x := by
    rintro (⟨h,rfl|rfl⟩|⟨h,rfl|rfl⟩) <;> simp [offerVun,h,
      show "pāda".dropRight 1 = "pād" from rfl,show "śata".dropRight 1 = "śat" from rfl]
  simp only [granted,List.mem_filter,Bool.or_eq_true,exactShares.iff_spec,
    exactTransfer.iff_spec,distributionSpec,transferSpec]
  change _ ∧ (((x.earlier ≠ [] ∧ x.numeralFirst ∧ Paired x e) ∧ x.distributive) ∨
    ((x.earlier ≠ [] ∧ x.numeralFirst ∧ Paired x e) ∧ x.distributive = false ∧ _)) ↔ _
  unfold Context
  by_cases he : Paired x e
  · cases x.distributive <;> simp [paired he,he,and_assoc]
  · simp [he]

def vunBody :=
  if EndingChanges.glideRun ⟨.otherAffix,['v','u'],[0],['a','k','a']⟩
  then ['a','k','a'] else ['v','u']

def gradeEdge (w : String) (cs : List Char) : Bases.Edge :=
  ⟨if w = "pād" then [.p,.a,.d] else [.«ś»,.a,.t],some {
    family := .afterSupThroughKap "vun",
    onset := if cs.head? = some 'a' then .a else .v,markers := [.n]},.bha⟩

def trial (w : String) (lost : Bool) : StemElisions.Bha :=
  {prior := [], part := if lost && w == "pād" then .padFromPada else .other,
   body := if w = "pād" then "pAd".toList else "Sat".toList,
   bha := Bases.classify Bases.bha (gradeEdge w vunBody),
   following := {sounds := vunBody, marks := ['n']},taddhita := true,out := "pad".toList}

def adjust (ws : List String) (lost : Bool) :=
  if StemElisions.foot (trial (ws.getLast?.getD "") lost)
  then ws.dropLast ++ ["pad"] else ws

inductive Share where
  | phrase (members : List String)
  | derived (members : List String) (affix : String) (feminine : Bool)
  deriving DecidableEq

def emitShare (x : Amount) : Extension → Share
  | .expression => .phrase (x.earlier ++ [x.final])
  | .vun ws lost fem => .derived (adjust ws lost) (String.mk vunBody) fem

theorem vun_eq : vunBody = ['a','k','a'] := by
  unfold vunBody
  rw [if_pos ((EndingChanges.exactYuVu.iff_spec _).mpr
    ⟨.inr rfl,by simp,.inr ⟨rfl,rfl⟩⟩)]

theorem adjust_eq (ws : List String) :
    adjust (ws ++ ["pād"]) true = ws ++ ["pad"] ∧
    adjust (ws ++ ["śat"]) true = ws ++ ["śat"] := by
  have b (w : String) : Bases.classify Bases.bha (gradeEdge w vunBody) = true := by
    rw [vun_eq,Bases.exactBha.iff_spec]
    refine ⟨_,rfl,⟨.inr ⟨_,rfl⟩,rfl⟩,?_,.inr ?_,rfl⟩ <;> decide
  simp [adjust,StemElisions.exactFoot.iff_spec,StemElisions.Foot,StemElisions.LocalEdit,
    trial,b,show "pAd".toList = ['p','A','d'] from rfl,
    show "Sat".toList = ['S','a','t'] from rfl]

def allot (x : Amount) := (granted x).map (emitShare x)

def Allotment (x : Amount) (s : Share) := Context x ∧
  ((x.final = "pāda" ∧ (s = .derived (x.earlier ++ ["pad"]) "aka" true ∨
      s = .phrase (x.earlier ++ [x.final]))) ∨
   (x.final = "śata" ∧ (s = .derived (x.earlier ++ ["śat"]) "aka" true ∨
      s = .phrase (x.earlier ++ [x.final]))))

-- connects: Panini.Certified.CompoundSuffixes | Panini.Certified.StemElisions | allot_iff | Only the vun branch with independent a loss exposes pād for shortening after the vowel onset gives bha.
theorem allot_iff (x : Amount) (s : Share) : s ∈ allot x ↔ Allotment x s := by
  simp only [allot,List.mem_map,granted_iff,Paired,Allotment]
  have a : emitShare x (.vun (x.earlier ++ ["pād"]) true true) =
      .derived (x.earlier ++ ["pad"]) "aka" true := by
    rw [emitShare,(adjust_eq _).1,vun_eq]
  have b : emitShare x (.vun (x.earlier ++ ["śat"]) true true) =
      .derived (x.earlier ++ ["śat"]) "aka" true := by
    rw [emitShare,(adjust_eq _).2,vun_eq]
  have c : emitShare x .expression = .phrase (x.earlier ++ [x.final]) := rfl
  simp only [and_or_left,or_and_right,exists_or,and_assoc]
  simp [a,b,c,eq_comm (a := s)]

example : allot ⟨["dvi"],"pāda",true,true,.other⟩ =
    [.derived ["dvi","pad"] "aka" true,.phrase ["dvi","pāda"]] ∧
    allot ⟨["tri"],"śata",true,false,.penalty⟩ =
    [.derived ["tri","śat"] "aka" true,.phrase ["tri","śata"]] ∧
    allot ⟨["tri"],"śata",true,false,.other⟩ = [] ∧
    allot ⟨[],"pāda",true,false,.donation⟩ = [] := by decide

end Counting

/-! ## Borrow a suffix from another construction

Use the competing pairs of 4.2.48 for keśa and aśva, including their
ordinary alternatives (Nyāsa and Bālamanoramā as in Certified.Associations).
The comparison has its own genitive dependency and aggregate reading.
Earlier analyses supply the rest of the catalogue. The current
construction has its own nominative link, and the *items* determine
plurality as in the Kāśikā and Nyāsa on 5.4.21–22. Two items do not
suffice for borrowing, but leave the 5.4.21 options intact.
-/

section Abundance

structure Prior where
  analysis : Nat
  frame : Associations.Frame
  facts : Associations.Group

structure Supply where
  name : String
  analysis : Nat
  members : Nat
  item : Nat
  intended : Nat
  role : PrefixMeanings.CaseRole
  facts : List PrefixMeanings.Fact
  prior : List Prior
  others : List Parallel := []

open Associations in
def pairs (p : Prior) :=
  ["yañ","ṭhak","cha","aṇ"].filter fun t =>
    collect optionalPair ⟨p.frame,p.facts,
      (p.frame.source.token,⟨p.frame.source.stem,t,.live⟩)⟩

def Independent (p : Prior) (t : String) : Prop :=
  Associations.Related p.frame 5 ∧ p.facts.denotes = .aggregate ∧
    p.facts.sourceRole = .member ∧
    Associations.Final Associations.HairHorse p.frame.source.stem p.facts t

open Associations in
theorem pairs_iff (p : Prior) (t : String) : t ∈ pairs p ↔ Independent p t := by
  have allowed (u : Part) (h : HairHorse u p.facts t) :
      t ∈ ["yañ","ṭhak","cha","aṇ"] := by
    rcases h with ⟨_,rfl|rfl⟩|⟨_,rfl|rfl⟩ <;> decide
  rw [pairs,List.mem_filter,exactHairHorse.iff_spec]
  simp only [Collective,Permits,Allows,community,Attached,true_and,and_assoc,Independent]
  apply and_iff_right_of_imp
  rintro ⟨_,_,_,h|⟨_,_,h⟩⟩ <;> exact allowed _ h

def catalogue (x : Supply) : List Parallel :=
  x.others ++ x.prior.flatMap fun p =>
    (pairs p).map fun t => ⟨p.frame.source.stem,p.analysis,.aggregate,t⟩

def Source (x : Supply) (t : String) : Prop :=
  (⟨x.name,x.analysis,.aggregate,t⟩ : Parallel) ∈ x.others ∨
  ∃ p ∈ x.prior, p.frame.source.stem = x.name ∧ p.analysis = x.analysis ∧ Independent p t

theorem catalogue_iff (x : Supply) (t : String) :
    (⟨x.name,x.analysis,.aggregate,t⟩ : Parallel) ∈ catalogue x ↔ Source x t := by
  simp [catalogue,Source,pairs_iff,and_assoc,and_left_comm,and_comm]

def abundance (x : Supply) (a : Use) : Plenty :=
  ⟨x.name,x.analysis,x.members,x.item,x.intended,x.role,x.facts,catalogue x,a⟩

def ordinary (x : Supply) : List Use :=
  if PrefixMeanings.plenty (familiar (abundance x .phrase)) then
    [.phrase,.add x.name "mayaṭ"] else []

def extend (x : Supply) : List Use :=
  ordinary x ++ (borrow (abundance x .phrase)).filter (fun a => many (abundance x a))

def Rich (x : Supply) : Prop :=
  x.role = .nominative ∧ ((x.intended = x.item ∧ .abundant x.item ∈ x.facts) ∨
    .abundantIn x.item x.intended ∈ x.facts)

def Alternatives (x : Supply) (a : Use) : Prop :=
  Rich x ∧ (a = .phrase ∨ a = .add x.name "mayaṭ" ∨
    (2 < x.members ∧ ∃ t, Source x t ∧ a = .add x.name t))

-- connects: Panini.Certified.Associations | Panini.Certified.CompoundSuffixes | extend_iff | Transfer both restored collective alternatives when the analysis matches, with no genitive requirement on the abundant items themselves.
theorem extend_iff (x : Supply) (a : Use) : a ∈ extend x ↔ Alternatives x a := by
  have h : a ∈ borrow (abundance x .phrase) ↔
      ∃ t, Source x t ∧ a = .add x.name t := by
    simpa only [abundance,catalogue_iff] using (borrow_iff (abundance x a))
  have o : a ∈ ordinary x ↔ Rich x ∧ (a = .phrase ∨ a = .add x.name "mayaṭ") := by
    have r : PrefixMeanings.plenty (familiar (abundance x .phrase)) = true ↔ Rich x :=
      abundant_iff _
    unfold ordinary
    split <;> rename_i k <;> simp [← r,k]
  rw [extend,List.mem_append,o,List.mem_filter,h,exactAbundance.iff_spec]
  change _ ∨ (_ ∧ Rich x ∧ 2 < x.members ∧
    (a = .phrase ∨ a = .add x.name "mayaṭ" ∨
      ∃ t, (⟨x.name,x.analysis,.aggregate,t⟩ : Parallel) ∈ catalogue x ∧
        a = .add x.name t)) ↔ _
  simp only [catalogue_iff,Alternatives]
  constructor
  · rintro (⟨r,u|v⟩|⟨p,r,n,_⟩)
    · exact ⟨r,.inl u⟩
    · exact ⟨r,.inr (.inl v)⟩
    · exact ⟨r,.inr (.inr ⟨n,p⟩)⟩
  · rintro ⟨r,u|v|⟨n,p⟩⟩
    · exact .inl ⟨r,.inl u⟩
    · exact .inl ⟨r,.inr v⟩
    · exact .inr ⟨p,r,n,.inr (.inr p)⟩

private def horse : Prior :=
  ⟨4,⟨⟨1,"aśva",.sup 17⟩,2,[1,2],[(1,2)]⟩,{denotes := .aggregate,sourceRole := .member}⟩

private def herd : Supply :=
  {name := "aśva",analysis := 4,members := 10,item := 3,intended := 5,
   role := .nominative,facts := [.abundantIn 3 5],prior := [horse],
   others := [⟨"aśva",4,.place,"ṭhak"⟩,⟨"aśva",6,.aggregate,"yañ"⟩]}

example : extend herd =
    [.phrase,.add "aśva" "mayaṭ",.add "aśva" "cha",.add "aśva" "aṇ"] ∧
    extend {herd with members := 2} = [.phrase,.add "aśva" "mayaṭ"] ∧
    extend {herd with prior := [{horse with frame := {horse.frame with dependencies := []}}]} =
      [.phrase,.add "aśva" "mayaṭ"] ∧
    extend {herd with intended := 9} = [] := by decide

end Abundance

/-! ## The same affix from different analyses

The three lexical grants preserve meaning and explicitly allow the
unextended expression. The other two contribute their special affix
on the derivative branch. An optional animal analysis gives the
characteristic of the named animal. The record of a reproach identifies
the base's referent, the target, and all invoked grounds. Neither
classificatory attenuation nor use as a ground of reproach requires
the lexical svārtha test. Do not multiply a kan alternative when there
are two grounds for it. The comparison is confined to these five rules.

Readings follow the Kāśikā and Nyāsa notes in Certified.Diminutives at
5.3.91 and 95 and Certified.CompoundSuffixes at 5.4.3, 34, 38.
-/

structure Study where
  base : Input
  animal : Option Diminutives.Animal := none
  reproach : Diminutives.Reproach := ⟨0,none,[]⟩

inductive Ending where
  | kan | starac | thak | an
  deriving DecidableEq

inductive Edit where
  | plain
  | add (source : String) (affix : Ending)
  deriving DecidableEq

def lexical (x : Input) (c : Choice) :=
  give varieties .kan Input.key ⟨x,c⟩ ||
  give vinaya .thak shorten ⟨x,c⟩ ||
  give prajna .an Input.key ⟨x,c⟩

def classUse (x : Input) : Prop :=
  (x.mode = .subtypeBearer ∨ x.mode = .similarBearer) ∧ Sthuladi x

def countedWise (x : Input) : Prop :=
  x.key ∈ prajnaFree ∨ (x.key = "vidan" ∧ x.satrOfVid) ∨
    (x.key = "śrotra" ∧ x.domain = .body) ∨
    (x.key = "juhvat" ∧ x.domain = .blackAntelope)

def shortened (x : Input) := if x.key = "upāya" then "upaya" else x.key

theorem shorten_eq (x : Input) : shorten x = shortened x := by
  by_cases h : x.key = "upāya" <;> simp [shorten,shortened,h]

def Weak (w : String) (a : Diminutives.Animal) : Prop :=
  (w = "vatsa" ∧ a.stage = 2) ∨ (w = "ukṣan" ∧ a.stage = 3) ∨
  (w = "aśva" ∧ a.damHorse ∧ a.sire = .donkey) ∨
  (w = "ṛṣabha" ∧ a.loadCapacity < a.normalLoad)

def Indirect (r : Diminutives.Reproach) :=
  r.referent ∈ r.invoked ∧ ∃ t, r.target = some t ∧ t ≠ r.referent

open Diminutives in
def accept (x : Study) : Edit → Bool
  | .plain => lexical x.base .unextended
  | .add w .kan => lexical x.base (.attach w .kan) ||
      (w == x.base.key && run rebuke ⟨x.reproach,.kan⟩)
  | .add w .starac =>
      w == x.base.key && x.animal.any fun a => run attenuation ⟨(w,a),.«ṣṭarac»⟩
  | .add w .thak => lexical x.base (.attach w .thak)
  | .add w .an => lexical x.base (.attach w .an)

def Grant (x : Study) : Edit → Prop
  | .plain => Same x.base ∧ (classUse x.base ∨ Vinayadi x.base.key ∨ countedWise x.base)
  | .add w .kan => (Same x.base ∧ classUse x.base ∧ w = x.base.key) ∨
      (w = x.base.key ∧ Indirect x.reproach)
  | .add w .starac => w = x.base.key ∧ ∃ a, x.animal = some a ∧ Weak w a
  | .add w .thak => Same x.base ∧ Vinayadi x.base.key ∧ w = shortened x.base
  | .add w .an => Same x.base ∧ countedWise x.base ∧ w = x.base.key

theorem accept_iff (x : Study) (e : Edit) : accept x e = true ↔ Grant x e := by
  have any (p : Diminutives.Animal → Bool) :
      x.animal.any p = true ↔ ∃ a, x.animal = some a ∧ p a := by
    cases x.animal <;> simp
  cases e
  case' add w s => cases s
  all_goals
    simp [accept,lexical,exactVariety.iff_spec,exactVinaya.iff_spec,exactPrajna.iff_spec,
      varietySpec,vinayaSpec,prajnaSpec,May,Diminutives.exactWeakened.iff_spec,
      Diminutives.exactReproach.iff_spec,Diminutives.animalSpec,Diminutives.rebukeSpec,
      any,Grant,classUse,countedWise,shortened,Indirect,Weak,
      and_assoc,and_or_left,or_assoc]

def slate (x : Study) : List Edit :=
  [.plain,.add x.base.key .kan,.add x.base.key .starac,
   .add (shorten x.base) .thak,.add x.base.key .an]

def pick (x : Study) := (slate x).filter (accept x)

theorem once (x : Study) : (pick x).Nodup := by
  apply List.Pairwise.filter
  simp [slate]

theorem pick_iff (x : Study) (e : Edit) : e ∈ pick x ↔ Grant x e := by
  rw [pick,List.mem_filter,accept_iff]
  apply and_iff_right_of_imp
  cases e with
  | plain => simp [slate]
  | add w s =>
    cases s <;> simp [slate,Grant,shorten_eq]
    · rintro (⟨_,_,h⟩|⟨h,_⟩) <;> exact h
    · exact fun h _ _ _ => h

/-! ## Project retained markers onto the vowel tier

The analyst supplies the surviving left portion in SLP1 for each
source and suffix after independent grading, deletion or boundary
changes. Look this up on the selected source, including any
shortening of upāya.
We compute the surviving *vowels* of the suffix. This avoids assuming
any particular consonant spelling of ṣṭarac. For ṭhak test the edge
before deletion. In the vinayādi list all possible final letters
(a, i, t) are identical in IAST and SLP1. The 7.3.51 substitution
takes precedence over 7.3.50, changing both the length of the
accent tier and its last index.

Follow the assignment of initial accent from n, final accent from c
and k, and ordinary affix accent with ṇ (compare Whole.KinName).
This stops before further exceptions or dependent pitch effects.
See Certified.AccentBases at 6.1.164–165 and 197. The plain option
receives no *new* accent.
-/

open Batch.B132 (Pattern nuclei acute)

def reduced (w : String) :=
  RootGrades.thaRun ⟨.other (w.data.getLast?.getD ' '),['W','a'],['k','a']⟩

def suffixVowels (w : String) : Ending → String
  | .kan | .an => "a"
  | .starac => "aa"
  | .thak =>
    if reduced w then "a"
    else if VrddhiBases.thaRun ⟨.affix,['W','a'],['i','k','a']⟩ then "ia"
    else ""

def KFinal (w : String) : Prop :=
  w.data.getLast? ∈ [some 'u',some 'U',some 'f',some 'F',some 'x',some 't',some 'X']

def Vowels (w : String) (s : Ending) (v : String) : Prop :=
  ((s = .kan ∨ s = .an) ∧ v = "a") ∨ (s = .starac ∧ v = "aa") ∨
    (s = .thak ∧ ((KFinal w ∧ v = "a") ∨ (¬ KFinal w ∧ v = "ia")))

theorem suffixVowels_iff (w : String) (s : Ending) (v : String) :
    v = suffixVowels w s ↔ Vowels w s v := by
  have k : reduced w = true ↔ KFinal w := by
    rw [reduced,RootGrades.exactTha.iff_spec]
    cases h : w.data.getLast? <;> simp [RootGrades.SubstituteK,KFinal,h]
  have g : VrddhiBases.thaRun ⟨.affix,['W','a'],['i','k','a']⟩ = true :=
    (VrddhiBases.exactTha.iff_spec _).mpr ⟨rfl,['a'],rfl,rfl⟩
  cases s <;> by_cases a : KFinal w <;> simp [suffixVowels,Vowels,g,k,a]

def marked : Ending → List Char
  | .kan => ['n']
  | .starac => ['z','c']
  | .thak => ['k']
  | .an => ['R']

def patternOK (base : String) (s : Ending) (v : String) (p : Pattern) :=
  let q : AccentBases.Ask :=
    ⟨{base,ending := v,markers := marked s,taddhita := true},p⟩
  AccentBases.nasal q || AccentBases.markedSecondary q 'c' ||
    AccentBases.markedSecondary q 'k' ||
    (q.f.markers == ['R'] && AccentBases.put q (nuclei base))

def patterns (base : String) (s : Ending) (v : String) :=
  let n := nuclei base + nuclei v
  ((List.range n).map fun i => acute i (n - i - 1)).filter (patternOK base s v)

def place (base : String) (s : Ending) (v : String) :=
  match s with
  | .kan => 0
  | .an => nuclei base
  | .starac | .thak => nuclei base + nuclei v - 1

def Pitch (base : String) (s : Ending) (v : String) (p : Pattern) :=
  let n := nuclei base + nuclei v
  let i := place base s v
  i < n ∧ p = acute i (n - i - 1)

open AccentBases in
theorem patterns_iff (base : String) (s : Ending) (v : String) (p : Pattern) :
    p ∈ patterns base s v ↔ Pitch base s v p := by
  have h : patternOK base s v p = true ↔ Pitch base s v p := by
    cases s <;> simp [patternOK,exactNasals.iff_spec,exactCitSecondary.iff_spec,
      exactKitSecondary.iff_spec,put_iff,marked,Nasal,CitSecondary,Cit,KitSecondary,
      Initial,Ult,Peak,size,Pitch,place]
  simp only [patterns,List.mem_filter,h,List.mem_map,List.mem_range]
  exact and_iff_right_of_imp fun a => ⟨_,a.1,a.2.symm⟩

inductive Result where
  | original (source : String)
  | accented (source : String) (ending : Ending) (left vowels : String) (pitch : Pattern)
  deriving DecidableEq

def finish (x : Study) (left : String → Ending → String) : Edit → List Result
  | .plain => [.original x.base.key]
  | .add w s =>
    let v := suffixVowels w s
    (patterns (left w s) s v).map (Result.accented w s (left w s) v)

def run (x : Study) (left : String → Ending → String) := (pick x).flatMap (finish x left)

def Outcome (x : Study) (left : String → Ending → String) : Result → Prop
  | .original w => Grant x .plain ∧ w = x.base.key
  | .accented w s b v p =>
    Grant x (.add w s) ∧ b = left w s ∧ Vowels w s v ∧ Pitch b s v p

-- connects: Panini.Certified.Diminutives | Panini.Certified.AccentBases | run_iff | Project n of reproach kan or c of ṣṭarac onto the actual vowel tier of the same choice.
theorem run_iff (x : Study) (left : String → Ending → String) (r : Result) :
    r ∈ run x left ↔ Outcome x left r := by
  simp only [run,List.mem_flatMap,pick_iff]
  constructor
  · rintro ⟨_|⟨w,s⟩,h,k⟩
    · obtain rfl := List.mem_singleton.mp k
      exact ⟨h,rfl⟩
    · obtain ⟨p,a,rfl⟩ := List.mem_map.mp k
      exact ⟨h,rfl,(suffixVowels_iff _ _ _).mp rfl,(patterns_iff _ _ _ _).mp a⟩
  · cases r with
    | original w =>
      rintro ⟨h,rfl⟩
      exact ⟨_,h,List.mem_singleton.mpr rfl⟩
    | accented w s b v p =>
      rintro ⟨h,rfl,a,k⟩
      obtain rfl := (suffixVowels_iff _ _ _).mpr a
      exact ⟨_,h,List.mem_map.mpr ⟨_,(patterns_iff _ _ _ _).mpr k,rfl⟩⟩

/-- Every licensed attachment yields one and only one pair of suffix
vowels and accent pattern, even when the surviving left part has no vowel. -/
theorem retained (x : Study) (left : String → Ending → String) (w : String) (s : Ending) :
    Grant x (.add w s) ↔ ∃ vp : String × Pattern,
      .accented w s (left w s) vp.1 vp.2 ∈ run x left ∧
        ∀ vp' : String × Pattern, .accented w s (left w s) vp'.1 vp'.2 ∈ run x left →
          vp' = vp := by
  let v := suffixVowels w s
  let n := nuclei (left w s) + nuclei v
  let i := place (left w s) s v
  have vOk : Vowels w s v := (suffixVowels_iff _ _ _).mp rfl
  have pos : 0 < nuclei v := by
    rcases vOk with ⟨_,h⟩|⟨_,h⟩|⟨_,⟨_,h⟩|⟨_,h⟩⟩ <;> rw [h] <;> decide
  have idx : i < n := by
    have good (q : Ending) : place (left w s) q v < n := by
      unfold n
      cases q <;> simp only [place] <;> omega
    exact good s
  simp only [run_iff,Outcome,true_and]
  constructor
  · intro g
    refine ⟨⟨v,acute i (n-i-1)⟩,⟨g,vOk,idx,rfl⟩,?_⟩
    rintro ⟨t,p⟩ ⟨_,a,_,h⟩
    have ht : t = v := (suffixVowels_iff _ _ _).mpr a
    subst t
    exact Prod.ext rfl h
  · rintro ⟨_,⟨g,_⟩,_⟩
    exact g

private def animal : Study :=
  {base := {key := "aśva"}, animal := some ⟨1,true,.donkey,7,7⟩}

private def sesame : Study :=
  {base := {key := "kṛṣṇa",domain := .sesame,mode := .subtypeBearer},
   reproach := ⟨1,some 2,[1]⟩}

example : run animal (fun _ _ => "aSva") =
    [.accented "aśva" .starac "aSva" "aa" [.low,.low,.low,.udatta]] ∧
    run {animal with animal := some ⟨1,true,.other,7,7⟩} (fun _ _ => "aSva") = [] := by decide

example : run sesame (fun _ _ => "kfzRa") =
    [.original "kṛṣṇa",.accented "kṛṣṇa" .kan "kfzRa" "a" [.udatta,.low,.low]] ∧
    pick {sesame with base := {sesame.base with domain := .rice}} = [.add "kṛṣṇa" .kan] ∧
    pick {sesame with
      base := {sesame.base with domain := .rice},
      reproach := ⟨1,some 1,[1]⟩} = [] := by decide

example : run {base := {key := "upāya"}} (fun w _ => if w = "upaya" then "Opay" else "") =
    [.original "upāya",.accented "upaya" .thak "Opay" "ia" [.low,.low,.low,.udatta]] ∧
    suffixVowels "akasmāt" .thak = "a" ∧
    pick {base := {key := "vidan",satrOfVid := true}} =
      [.plain,.add "vidan" .an] ∧
    pick {base := {key := "vidan"}} = [] ∧
    pick {base := {key := "upāya",intended := 2}} = [] := by decide

example : run {base := {key := "prajña"}} (fun _ _ => "prAjY") =
    [.original "prajña",.accented "prajña" .an "prAjY" "a" [.low,.udatta]] ∧
    run {base := {key := "prajñā"}} (fun _ _ => "prAjY") = [] := by decide

end Panini.Whole.MinorExtensions
