import Panini.Whole.ShortName
import Panini.Whole.ClassStem
import Panini.Whole.StriyaSurface
import Panini.Certified.InitialGrade

/-!
# Two instances of ṭāp around diminutive ka

ShortName stops with the chosen suffix and its support. Here that support
itself results from a first feminine grant. Shortening before the chosen
ka produces the *first* a in aka. A fresh ṭāp contracts with the second.
The short a now before k can be changed, left alone, or replaced by ā.
The choice is still audible when the second ā changes before ṭā or os.

Scope is the affix branch of 4.1.82 for one uncompounded nominal,
diminished quantity on comparable ranks, ordinary non-name senses,
and an analysed gender and case slot. The lexical inventory supplies
the ajādi entries and masculine counterparts. No root-final y/k, tyak,
tyap, internal akac, kap, internal suP, further feminine overrides,
accent, vocative or external sandhi. Assume the inner case ending has
been removed. In the paired reading combine the ordinary and northern
choices. The ācārya reading differs only in the environment of 7.3.48,
where the long replacement displaces both short outputs. A shortened
candidate there is a proposal, never an obligatory intermediate sound.

Kāśikā on the four initial feminines, the scope of ka, diminution,
contraction, shortening and the ordinary i proposal
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.70.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.85.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.13.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.44.htm

At 46 the Kāśikā gives caṭakikā and caṭakakā against aśvikā.
At 47 it gives ajakā and ajikā. At 48–49 it gives khaṭvakā,
khaṭvikā and khaṭvākā. Nyāsa at 48 specifies the exclusively
feminine use of khaṭvā and at 49 the obligatory replacement.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.46.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.47.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.48.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.49.htm

The pairing with the particular amount readings and the oblique
diminutives below are predictions. Compare the simple base khaṭvā,
khaṭvayā and khaṭvayoḥ in the Kāśikā.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.105.htm
-/

namespace Panini.Whole.EarlyAp

open Certified
open VrddhiBases (Text)
open Striya (Slot)

inductive Noun where
  | aja | asva | cataka | khatva
  deriving DecidableEq

def Noun.left : Noun → Text
  | .aja => "aj".toList
  | .asva => "aSv".toList
  | .cataka => "cawak".toList
  | .khatva => "Kawv".toList

def Noun.male : Noun → Option String
  | .aja => some "aja"
  | .asva => some "aśva"
  | .cataka => some "caṭaka"
  | .khatva => none

/-- SLP1 inside the two chapter-seven studies, IAST at the other interfaces. -/
def letters (p : Text) := p.flatMap fun
  | 'K' => ['k','h']
  | 'w' => ['ṭ']
  | 'S' => ['ś']
  | 'A' => ['ā']
  | v => [v]

inductive School where
  | paired | teachers
  deriving DecidableEq

structure Input where
  noun : Noun
  amount : Nat
  standard : Nat
  school : School := .paired
  slot : Slot := .subject
  gender : Batch.B063.Gender := .feminine

abbrev Domain (x : Input) : Prop :=
  x.gender = .feminine ∧ x.amount < x.standard

def original (x : Input) : Feminines.Stem :=
  { word := String.mk (letters x.noun.left ++ ['a']), gender := x.gender,
    classes := if x.noun = .khatva then [] else [.ajadi] }

def first (n : Noun) : Text := n.left ++ ['A']

def request (x : Input) (p : Text) : ShortName.Input :=
  { first := String.mk (letters p), intent := .measure .amount x.amount x.standard none }

theorem inner (x : Input) :
    Striya.introduce (original x) .aOrList ↔ x.gender = .feminine := by
  rw [Striya.introduction]
  have a : Feminines.Ends (original x) 'a' := ⟨letters x.noun.left,rfl⟩
  exact ⟨fun h => h.1.2,fun h => ⟨⟨rfl,h⟩,.inr a⟩⟩

/-- Diminution licenses precisely the ordinary ka with this whole
first feminine still intact. No separate choice of the suffix is input. -/
theorem selected (x : Input) (e : ShortName.Ending) (p : Text) :
    (e,p) ∈ ShortName.derive (request x (first x.noun)) ↔
      x.amount < x.standard ∧ e = .ka ∧ p = ShortName.tape (String.mk (letters (first x.noun))) := by
  let r := request x (first x.noun)
  have vowels : ShortName.Vocal r.sounds := by
    refine ⟨'A',?_,rfl⟩
    change 'A' ∈ ShortName.tape (String.mk (letters (first x.noun))) ++ []
    cases x.noun <;> decide
  have quantity : Diminutives.Below .amount r.size ↔ x.amount < x.standard := by
    rw [← Diminutives.lower_iff]
    simp [Diminutives.lower,r,request,ShortName.Input.size]
  have valid : ShortName.Domain r ↔ x.amount < x.standard := by
    have notShort : ¬ ShortName.Short r := by
      simp [ShortName.Short,Diminutives.Below,r,request,ShortName.Input.size]
    have neutral : ¬ ShortName.Attitude r := by
      simp [ShortName.Attitude,Comparisons.compassionate,Comparisons.associated,
        r,request,ShortName.Input.speech]
    simp [ShortName.Domain,vowels,neutral,quantity,notShort]
  have picks (a : ShortName.Ending) :
      ShortName.Selected r a ↔ x.amount < x.standard ∧ a = .ka := by
    rw [ShortName.Selected,valid]
    simp [ShortName.Specific,ShortName.Short,ShortName.Loss,ShortName.Regular,
      ShortName.Basic,ShortName.Alternative,Comparisons.plain,Comparisons.longName,
      Diminutives.Below,r,request,ShortName.Input.size,ShortName.Input.speech]
  rw [ShortName.derive_iff,ShortName.Derivation,picks]
  constructor
  · rintro ⟨⟨h,rfl⟩,hp⟩
    exact ⟨h,rfl,by simpa [ShortName.Support,ShortName.Input.sounds,r,request,
      show ShortName.tape "" = [] by rfl] using hp⟩
  · rintro ⟨h,rfl,rfl⟩
    exact ⟨⟨h,rfl⟩,by simp [ShortName.Support,ShortName.Input.sounds,request,
      show ShortName.tape "" = [] by rfl]⟩

def grant (x : Input) : Bool :=
  let old := first x.noun
  Striya.introduce (original x) .aOrList && Sandhi.homogeneous Striya.mergeSite &&
    (ShortName.derive (request x old)).contains (.ka,ShortName.tape (String.mk (letters old)))

-- connects: Panini.Whole.StriyaGround | Panini.Whole.ShortName | grant_iff | The old ṭāp must be licensed and coalesced on the very host that receives size-based ka.
theorem grant_iff (x : Input) : grant x ↔ Domain x := by
  have coalesces : Sandhi.homogeneous Striya.mergeSite :=
    (ClassStem.merger [Sandhi.aa]).mpr rfl
  simp only [grant,Bool.and_eq_true,inner,coalesces,List.contains_iff_mem,
    selected,and_true,Domain]

structure Boundary where
  old : Text
  short : Text
  male : Option String

def shortening (old : Text) : InitialGrade.Nominal :=
  let s : InitialGrade.Stem := ⟨old.dropLast,.aa,[]⟩
  ⟨s,.ap "ṭāp",.other "ka",['k','a'],InitialGrade.spell s [InitialGrade.brief s.v]⟩

def outer (p : Text) : Feminines.Stem :=
  { word := String.mk (letters p ++ ['k','a']), suffixName := "ka" }

def prepare (x : Input) : Option Boundary :=
  let old := first x.noun
  let q := shortening old
  if grant x && old.getLast? == some 'A' && InitialGrade.ka q &&
      Striya.introduce (outer q.out) .aOrList && Sandhi.homogeneous Striya.mergeSite
  then some ⟨old,q.out,x.noun.male⟩
  else none

def history (n : Noun) : Boundary :=
  ⟨first n,n.left ++ ['a'],n.male⟩

-- connects: Panini.Certified.InitialGrade | Panini.Whole.StriyaGround | prepared | Shortening the first ā before selected ka supplies the base for a fresh ṭāp, keeping the host of the earlier ā separately available.
theorem prepared (x : Input) :
    prepare x = if Domain x then some (history x.noun) else none := by
  have renew (p : Text) : Striya.introduce (outer p) .aOrList := by
    rw [Striya.introduction]
    exact ⟨⟨rfl,rfl⟩,.inr ⟨letters p ++ ['k'],by simp [outer]⟩⟩
  have coalesces : Sandhi.homogeneous Striya.mergeSite :=
    (ClassStem.merger [Sandhi.aa]).mpr rfl
  have cut : InitialGrade.ka (shortening (first x.noun)) := by
    rw [InitialGrade.exactKa.iff_spec]
    exact ⟨rfl,⟨rfl,by simp [shortening]⟩,by simp [shortening],
      (InitialGrade.reduced_iff _ _).mp rfl⟩
  have ends : (first x.noun).getLast? = some 'A' :=
    List.getLast?_eq_some_iff.mpr ⟨_,rfl⟩
  have body : (shortening (first x.noun)).out = x.noun.left ++ ['a'] := by
    cases x.noun <;> rfl
  simp only [prepare,Bool.and_eq_true,grant_iff,beq_iff_eq,ends,cut,renew,coalesces,
    and_true,body,history]

/- The lexical test uses the original feminine, while the site and
the vowel now before k are read from the actual shortened output. -/

def trial (m : Boundary) (v : Char) : VrddhiBases.Feminine :=
  { left := m.short.dropLast, vowel := m.short.getLast?.getD '?', next := 'k',
    position := .affix, following := .ap, source := .feminineAp,
    lemma := String.mk m.old, masculine := m.male.isSome,
    out := m.short.dropLast ++ [v,'k','A'] }

def varies (m : Boundary) :=
  let q := trial m 'a'
  VrddhiBases.earlierApRun q || VrddhiBases.bhastraRun q || VrddhiBases.noMasculineRun q

def choices (s : School) (m : Boundary) : List Char :=
  if s == .teachers && VrddhiBases.teachersRun (trial m 'A') then ['A']
  else (if VrddhiBases.apRun (trial m 'i') then ['i'] else []) ++
       (if varies m then ['a'] else [])

abbrev Paired (n : Noun) := n = .cataka ∨ n = .aja ∨ n = .khatva
abbrev Restored (x : Input) := x.school = .teachers ∧ x.noun = .khatva

def Allowed (x : Input) (v : Char) : Prop :=
  (Restored x ∧ v = 'A') ∨
  (¬ Restored x ∧ (v = 'i' ∨ (Paired x.noun ∧ v = 'a')))

open VrddhiBases in
theorem contact (n : Noun) (v : Char) : Contact (trial (history n) v) := by
  cases n <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

open VrddhiBases in
theorem variation (n : Noun) : varies (history n) ↔ Paired n := by
  have spells : Spells (trial (history n) 'a') 'a' := rfl
  have ap : (trial (history n) 'a').source = .feminineAp := rfl
  simp only [varies,Bool.or_eq_true,exactEarlierAp.iff_spec,exactBhastra.iff_spec,
    exactNoMasculine.iff_spec,EarlierAp,Bhastra,NoMasculine,contact,spells,or_true,
    and_true,true_and,ap,show Origin.feminineAp ≠ Origin.akac by decide,or_false,
    and_false,← precedingYK_iff]
  cases n <;> decide

open VrddhiBases in
theorem priority (x : Input) :
    choices x.school (history x.noun) =
      if Restored x then ['A'] else ['i'] ++ (if Paired x.noun then ['a'] else []) := by
  have regular : apRun (trial (history x.noun) 'i') :=
    (exactAp.iff_spec _).mpr ⟨contact ..,rfl⟩
  have long : teachersRun (trial (history x.noun) 'A') ↔ x.noun = .khatva := by
    have spells : Spells (trial (history x.noun) 'A') 'A' := rfl
    rw [exactTeachers.iff_spec]
    simp only [Teachers,contact,spells,true_and,and_true]
    cases x.noun <;> decide
  simp only [choices,Bool.and_eq_true,beq_iff_eq,long,regular,if_true,variation,Restored]

theorem choices_iff (x : Input) (v : Char) :
    v ∈ choices x.school (history x.noun) ↔ Allowed x v := by
  rw [priority]
  rcases x with ⟨(_|_|_|_),_,_,(_|_),_,_⟩ <;> simp [Allowed,Restored,Paired]

/-- A selected vowel is carried through the ordinary ending recital.
Only the final ā, after k, participates in the oblique contact. -/
def finish (m : Boundary) (v : Char) (k : Slot) : List (Char × String) :=
  let b := Striya.base (outer m.short) .aOrList
  (Striya.ending b k.caseOf k.number).filterMap fun u =>
    (Striya.realize (letters (m.short.dropLast ++ [v,'k'])) u).map fun w => (v,w)

def word (n : Noun) (v : Char) (k : Slot) :=
  String.mk (letters (n.left ++ [v,'k']) ++ k.tail)

-- connects: Panini.Whole.StriyaSlot | Panini.Whole.StriyaSurface | inflected | Read the surviving ending from the renewed ṭāp base, then inflect the body with the winner at the previous vowel.
theorem inflected (n : Noun) (v : Char) (k : Slot) :
    finish (history n) v k = [(v,word n v k)] := by
  have body : (history n).short.dropLast = n.left := by cases n <;> rfl
  unfold finish
  dsimp only
  rw [Striya.once _ _ _ (Striya.basis ..),body]
  change ((Striya.realize _ k.tag).map _).toList = _
  rw [Striya.realized]
  rfl

def run (x : Input) : List (Char × String) :=
  match prepare x with
  | none => []
  | some m => (choices x.school m).flatMap fun v => finish m v x.slot

def Reading (x : Input) (v : Char) (w : String) :=
  Domain x ∧ Allowed x v ∧ w = word x.noun v x.slot

theorem normalized (x : Input) :
    run x = if Domain x then
      (choices x.school (history x.noun)).map (fun v => (v,word x.noun v x.slot))
    else [] := by
  rw [run,prepared]
  by_cases good : Domain x
  · rw [if_pos good,if_pos good]
    dsimp only
    induction choices x.school (history x.noun) with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons,ih,inflected]; rfl
  · rw [if_neg good,if_neg good]

-- connects: Panini.Certified.InitialGrade | Panini.Certified.VrddhiBases | complete | The first ā shortened by diminutive ka reaches the pre-k competition and the winner is preserved even in the obliques of the second āp.
theorem complete (x : Input) (v : Char) (w : String) :
    (v,w) ∈ run x ↔ Reading x v w := by
  rw [normalized]
  simp only [List.mem_ite_nil_right,List.mem_map,choices_iff,Reading,Prod.mk.injEq]
  constructor
  · rintro ⟨h,_,ha,rfl,rfl⟩
    exact ⟨h,ha,rfl⟩
  · rintro ⟨h,ha,rfl⟩
    exact ⟨h,v,ha,rfl,rfl⟩

def grammar : Pass Input Char String where
  accepts := Domain
  allows := Reading
  run := run
  checked := complete
  progress x := by
    constructor
    · intro h
      by_cases r : Restored x
      · exact ⟨'A',_,h,.inl ⟨r,rfl⟩,rfl⟩
      · exact ⟨'i',_,h,.inr ⟨r,.inl rfl⟩,rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

theorem progress (x : Input) : Domain x ↔ run x ≠ [] := grammar.productive x

theorem readback (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Domain x ∧ ∃ v, Allowed x v ∧ w = word x.noun v x.slot := by
  rw [grammar.realizes]
  change (∃ v, Reading x v w) ↔ _
  simp only [Reading,exists_and_left]

/-- Oblique syncretism does not hide the preceding choice. Every
licensed surface in any fixed cell determines its pre-k vowel. -/
theorem visible {x : Input} {u v : Char} {w : String}
    (a : (u,w) ∈ run x) (b : (v,w) ∈ run x) : u = v := by
  obtain ⟨_,ha,ea⟩ := (complete ..).mp a
  obtain ⟨_,hb,eb⟩ := (complete ..).mp b
  have same : letters (x.noun.left ++ [u,'k']) ++ x.slot.tail =
      letters (x.noun.left ++ [v,'k']) ++ x.slot.tail :=
    congrArg String.toList (ea.symm.trans eb)
  simp only [List.append_cancel_right_eq,letters,
    List.flatMap_append,List.append_cancel_left_eq] at same
  rcases ha with ⟨_,rfl⟩ | ⟨_,rfl | ⟨_,rfl⟩⟩ <;>
    rcases hb with ⟨_,rfl⟩ | ⟨_,rfl | ⟨_,rfl⟩⟩ <;>
    first | rfl | (revert same; decide)

/-- Termination uses a fixed sequence of total checks, finite comparisons
and list scans. No search bound is imposed on the two size ranks. -/
theorem count (x : Input) :
    (run x).length = if Domain x then
      (if Restored x then 1 else if Paired x.noun then 2 else 1) else 0 := by
  rw [normalized]
  split
  · rw [List.length_map,priority]
    split
    · rfl
    · split <;> rfl
  · rfl

theorem bound (x : Input) : (run x).length ≤ 2 := by
  rw [count]
  split <;> repeat' first | split | decide

def small (n : Noun) : Input := { noun := n, amount := 1, standard := 2 }

theorem cited :
    grammar.outputs (small .asva) = ["aśvikā"] ∧
    grammar.outputs (small .cataka) = ["caṭakikā","caṭakakā"] ∧
    grammar.outputs (small .aja) = ["ajikā","ajakā"] ∧
    grammar.outputs (small .khatva) = ["khaṭvikā","khaṭvakā"] ∧
    grammar.outputs {small .khatva with school := .teachers} = ["khaṭvākā"] := by
  decide

theorem predicted :
    grammar.outputs {small .khatva with slot := .instrument} =
      ["khaṭvikayā","khaṭvakayā"] ∧
    grammar.outputs {small .khatva with slot := .instrument, school := .teachers} =
      ["khaṭvākayā"] ∧
    grammar.outputs {small .aja with slot := .genitive} = ["ajikayoḥ","ajakayoḥ"] ∧
    grammar.outputs {small .aja with slot := .locative} = ["ajikayoḥ","ajakayoḥ"] := by
  decide

theorem controls :
    run {small .aja with gender := .masculine} = [] ∧
    run {small .aja with amount := 2} = [] ∧
    "aśvakā" ∉ grammar.outputs (small .asva) ∧
    "khaṭvākā" ∉ grammar.outputs (small .khatva) ∧
    "khaṭvikayā" ∉ grammar.outputs {small .khatva with school := .teachers, slot := .instrument} ∧
    "ajākā" ∉ grammar.outputs {small .aja with school := .teachers} := by
  decide

end Panini.Whole.EarlyAp
