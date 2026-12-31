import Panini.Whole.LostNasal
import Panini.Whole.RootLoss
import Panini.Whole.NityaFinite
import Panini.Certified.ClusterChanges

/-!
# Optional śnu in the bhvādi entries akṣū and takṣū

The supplied readings are pervasion, thinning (as of wood) and rebuke
with sam. The lexical keys, ordinary third person and parasmaipada are
given. Test agent use, an unoccupied slot, ongoing time and the actor
count. Only singular and dual are covered. The output is the finite
component at pause. For rebuke, sam stays in the marked history. Its
junction with takṣ is outside the component. No prediction of other
senses, classes, voice licensing, accents or external sandhi.

Use LostNasal's ending analysis only. Neither its bhañj infix nor the
weak-stem elisions of RootLoss are at issue here. VedicEnd treats ta in
directives. Here an optional **stem sign** supplies both a possible
final ik and a possible dental nasal. Keep the alternative śap only
once, even when both the lexical permission and the default support it.

* [Kāśikā, 3.1.68 and 75–76](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/)
  gives the two pairs and the counterexample with speech.
* [Bālamanoramā, 3.1.75](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.75.htm)
  contrasts tip, tas and their effects on śnu, including ṇatva.
  [3.1.76](https://avg-sanskrit.org/sutras/3-1-76.html) extends that
  formation to takṣ in the stated sense.
* [1.2.4](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.4.htm)
  and [7.3.84](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm)
  for effective ṅit and guṇa. The internal contact and pause treatment
  concern disjoint sites, with no general tripādī scheduling claim.
-/

namespace Panini.Whole.DivStem

open Certified Batch Derivation Grammar
open LostNasal (Size)
open PastStems (Word)
abbrev Text := List Char

inductive Reading where
  | pervade | thin | rebuke
  deriving DecidableEq

structure Request where
  reading : Reading
  count : Nat
  time : Tense.Calendar
  meaning : PastStems.Use := .agent
  occupied : Option PastStems.Marker := none

def size (x : Request) : Size := if x.count = 1 then .one else .two

def entry : Reading → PastStems.Base
  | .pervade => .lex "akṣū.pervade"
  | _ => .lex "takṣū"

def spelling (r : Reading) : PastStems.Spelling :=
  .vocalized (if r = .pervade then [] else [.c "t"]) .a ["k","ṣ"]

def seed (x : Request) : PastStems.Input :=
  {root := entry x.reading, form := spelling x.reading, gana := .bhu,
   preverbs := if x.reading = .rebuke then ["sam"] else [],
   senses := if x.reading = .thin then [.makingThin] else [],
   meaning := x.meaning, current := x.occupied,
   next := .other (LostNasal.citation (size x)),
   sarva := Absolutives.assigns (LostNasal.designation (size x)) .sarvadhatuka}

def Domain (x : Request) :=
  Tense.Present x.time ∧ (x.count = 1 ∨ x.count = 2) ∧
    x.meaning = .agent ∧ x.occupied = none

def License (x : Request) (m : PastStems.Marker) :=
  Domain x ∧ (m = .sap ∨ (m = .snu ∧ (x.reading = .pervade ∨ x.reading = .thin)))

def counted (x : Request) :=
  Agreement.counted x.count .parasmai
    (Agreement.make .parasmai .prathama (LostNasal.number (size x)))

theorem number_iff (x : Request) : counted x ↔ x.count = 1 ∨ x.count = 2 := by
  rw [counted,Agreement.count_iff]
  by_cases h : x.count = 1 <;> simp [size,h,LostNasal.number,Personal.CountFits]

def signed (x : Request) (m : PastStems.Marker) :=
  let q := PastStems.trial (seed x) m
  Tense.ongoing {time := x.time,result := .give .lat} && counted x &&
    x.meaning != .objectAgent &&
    (PastStems.run PastStems.aks q || PastStems.run PastStems.taks q ||
      PastStems.run PastStems.sap q)

open PastStems in
theorem gives_iff (i : Input) (m k : PastStems.Marker) : Gives (trial i m) k ↔ m = k := by
  simp [Gives,StringAt,trial,execute,shape]

-- connects: Panini.Whole.LostNasal | Panini.Certified.PastStems | signed_iff | The counted ending supplies sārvadhātuka status to the actual vacant lexical slot before the two permissions are merged.
theorem signed_iff (x : Request) (m : PastStems.Marker) : signed x m ↔ License x m := by
  have sv : Absolutives.assigns (LostNasal.designation (size x)) .sarvadhatuka :=
    (Absolutives.exactSarva.iff_spec _).mpr (LostNasal.ending_ok _).2.2.1
  simp only [signed,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,number_iff,
    Tense.exactPresent.iff_spec,Tense.OngoingLaw,and_true,
    PastStems.exactAks.iff_spec,PastStems.exactTaks.iff_spec,PastStems.exactSap.iff_spec,
    PastStems.Aks,PastStems.Taks,PastStems.Sap,gives_iff,
    show (PastStems.trial (seed x) m).x = seed x from rfl,
    PastStems.Stem,PastStems.Vacant,PastStems.Agent,License,Domain]
  cases h : x.reading <;>
    cases u : x.meaning <;> simp [seed,sv,h,u,entry,and_assoc,or_comm,or_left_comm,or_assoc]
  all_goals exact fun _ _ v e => ⟨v,.inl e⟩

def menu (x : Request) := [PastStems.Marker.snu,.sap].filter (signed x)

theorem menu_iff (x : Request) (m : PastStems.Marker) : m ∈ menu x ↔ License x m := by
  rw [menu,List.mem_filter,signed_iff]
  exact and_iff_right_of_imp fun h => by
    rcases h.2 with rfl | ⟨rfl,_⟩ <;> simp

def placed (x : Request) (m : PastStems.Marker) := (PastStems.trial (seed x) m).out

theorem placement (x : Request) (m : PastStems.Marker) (w : Word) :
    PastStems.Gives ⟨seed x,w⟩ m ↔ w = placed x m :=
  (PastStems.shape_iff ⟨seed x,w⟩ _ _ _ _).symm

/-- The phonological projection is used only on the two root spellings.
The prefix stays outside this projection. -/
def encode : PastStems.Sound → Char
  | .c "t" => 't' | .v .a => 'a' | .c "k" => 'k' | .c "ṣ" => 'z'
  | _ => '?'

def body (m : PastStems.Marker) :=
  if m = .sap then (Markers.spell (Markers.audible Nitya.theme)).toList
  else RootLoss.signText m

def stem (w : Word) := w.left.map encode ++ body w.slot

def Segment (m : PastStems.Marker) :=
  (m = .sap ∧ Nitya.Theme ∧ body m = ['a']) ∨
  (m = .snu ∧ RootLoss.Sign m ∧ body m = ['n','u'])

theorem parsed {x : Request} {m : PastStems.Marker} (h : License x m) : Segment m := by
  rcases h.2 with rfl | ⟨rfl,_⟩
  · exact .inl ⟨rfl,Nitya.theme_ok,rfl⟩
  · have s : RootLoss.Sign .snu := .inr ⟨rfl,
      (ItMarkers.exactLashaku.iff_spec _).mp rfl,rfl,
      (Absolutives.exactSarva.iff_spec _).mp rfl,(Retention.exactClass.iff_spec _).mp rfl⟩
    exact .inr ⟨rfl,s,rfl⟩

/-! The ending and formative have separate indicator histories. The
grade test reads the entire new stem, including the audible sign. -/
def following (n : Size) : VerbAlternation.Suffix :=
  {cls := .sarva,tin := true,text := LostNasal.ending n,
   marks := if Retention.fromClass (LostNasal.strength n) then [.ng] else [.p]}

def trial (n : Size) (w : Word) (g : Text) : VerbAlternation.Site :=
  {left := (stem w).dropLast,trial := (stem w).getLast?.getD '?',
   right := [],a := following n,out := g}

def proposed (w : Word) :=
  (stem w).dropLast ++ B175.guna ((stem w).getLast?.getD '?')

def grade (n : Size) (w : Word) :=
  if VerbAlternation.regularRun (trial n w (proposed w)) then proposed w else stem w

def Grade (n : Size) (w : Word) (g : Text) :=
  VerbAlternation.Regular (trial n w g) ∨
  ((¬ ∃ z, VerbAlternation.Regular (trial n w z)) ∧ g = stem w)

theorem grade_iff (n : Size) (w : Word) (g : Text) :
    Grade n w g ↔ g = grade n w := by
  have one (z : Text) : VerbAlternation.Regular (trial n w z) ↔
      VerbAlternation.regularRun (trial n w (proposed w)) ∧ z = proposed w := by
    rw [← VerbAlternation.exactRegular.iff_spec]
    simp [VerbAlternation.regularRun,VerbAlternation.applyGrade,trial,proposed,and_assoc]
  simp only [Grade,one,exists_and_left,exists_eq',and_true,grade]
  split <;> simp_all

-- connects: Panini.Certified.Retention | Panini.Certified.VerbAlternation | grade_trigger | A placed śnu supplies the final u and only the p-bearing ending lets that site grade.
theorem grade_trigger {x : Request} {m : PastStems.Marker} (h : License x m) :
    (∃ g, VerbAlternation.Regular (trial (size x) (placed x m) g)) ↔
      m = .snu ∧ x.count = 1 := by
  have strength : Retention.fromClass (LostNasal.strength (size x)) ↔ size x = .two :=
    (Retention.exactClass.iff_spec _).trans (LostNasal.ending_ok _).2.2.2.1
  have can (w : Word) : (∃ g, VerbAlternation.Regular (trial (size x) w g)) ↔
      VerbAlternation.free (following (size x)) ∧
        (stem w).getLast?.getD '?' ∈ VerbAlternation.ik := by
    simp [← VerbAlternation.exactRegular.iff_spec,VerbAlternation.regularRun,
      VerbAlternation.applyGrade,trial]
  have free : VerbAlternation.free (following (size x)) ↔ x.count = 1 := by
    simp only [VerbAlternation.free_iff,VerbAlternation.Free,VerbAlternation.Verbal,
      following,strength]
    by_cases c : x.count = 1 <;> simp [size,c]
  rw [can,free]
  rcases h.2 with rfl | ⟨rfl,_⟩
  · have k : (stem (placed x .sap)).getLast?.getD '?' ∉ VerbAlternation.ik := by
      simp [stem,placed,PastStems.trial,PastStems.execute,PastStems.shape,
        show body .sap = ['a'] from rfl,VerbAlternation.ik]
    simp [k]
  · have k : (stem (placed x .snu)).getLast?.getD '?' ∈ VerbAlternation.ik := by
      simp [stem,placed,PastStems.trial,PastStems.execute,PastStems.shape,
        show body .snu = ['n','u'] from rfl,VerbAlternation.ik]
    simp [k]

/-! Recover the two segments flanking the original marker boundary
in the graded stem. On the śap branch the right member is a. -/
def letter : Option Char → ClusterChanges.Letter
  | some 'z' => ClusterChanges.lit .«ṣ»
  | some 'n' => ClusterChanges.lit .n
  | some 'a' => ClusterChanges.lit .a
  | _ => .other

def contact (w : Word) (g : Text) : ClusterChanges.Local :=
  let j := w.left.length
  let src := letter (g.take j).getLast?
  ⟨{src,target := letter g[j]?,out := [src,ClusterChanges.lit .«ṇ»]},0,0⟩

def nasal (w : Word) (g : Text) :=
  if ClusterChanges.adjacent (contact w g) then g.set w.left.length 'R' else g

def Contact (w : Word) (g z : Text) :=
  (ClusterChanges.AdjacentSpec (contact w g) ∧ z = g.set w.left.length 'R') ∨
  (¬ ClusterChanges.AdjacentSpec (contact w g) ∧ z = g)

theorem contact_iff (w : Word) (g z : Text) : Contact w g z ↔ z = nasal w g := by
  rw [Contact,nasal,← ClusterChanges.exactAdjacent.iff_spec]
  cases ClusterChanges.adjacent (contact w g) <;> simp

/-- The last s of tas is still present in this internal component.
The change at the medial boundary is local and leaves the ending intact. -/
def component (n : Size) (w : Word) (g : Text) :=
  nasal w g ++ LostNasal.ending n

structure History where
  marker : PastStems.Marker
  marked : Word
  graded : Text

def Evidence (x : Request) (t : History) (v : Text) :=
  License x t.marker ∧ LostNasal.Ending (size x) ∧
  PastStems.Gives ⟨seed x,t.marked⟩ t.marker ∧ Segment t.marker ∧
  Grade (size x) t.marked t.graded ∧
  ∃ z, Contact t.marked t.graded z ∧ v = z ++ LostNasal.ending (size x)

def realize (x : Request) (m : PastStems.Marker) : History × Text :=
  let w := placed x m
  let g := grade (size x) w
  (⟨m,w,g⟩,component (size x) w g)

def run (x : Request) := (menu x).map (realize x)

-- connects: Panini.Certified.PastStems | Panini.Certified.VerbAlternation | run_iff | Feed each retained class-sign string to the final-ik test with its assigned tiṅ history.
-- connects: Panini.Certified.VerbAlternation | Panini.Certified.ClusterChanges | run_iff | Test the actual graded boundary for a dental n after ṣ and change only that segment.
theorem run_iff (x : Request) (t : History) (v : Text) :
    (t,v) ∈ run x ↔ Evidence x t v := by
  rw [run,List.mem_map]
  constructor
  · rintro ⟨m,h,e⟩
    have k := (menu_iff ..).mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨k,LostNasal.ending_ok _,(placement ..).mpr rfl,parsed k,
      (grade_iff ..).mpr rfl,_,(contact_iff ..).mpr rfl,rfl⟩
  · rcases t with ⟨m,w,g⟩
    simp only [Evidence,placement,grade_iff,contact_iff]
    rintro ⟨h,_,rfl,_,rfl,z,rfl,rfl⟩
    exact ⟨m,(menu_iff ..).mpr h,rfl⟩

theorem witness {x : Request} (h : Domain x) : realize x .sap ∈ run x :=
  List.mem_map.mpr ⟨.sap,(menu_iff ..).mpr ⟨h,.inl rfl⟩,rfl⟩

theorem progress (x : Request) : Domain x ↔ ∃ t v, Evidence x t v := by
  constructor
  · exact fun h => ⟨_,_,(run_iff ..).mp (witness h)⟩
  · exact fun ⟨_,_,h⟩ => h.1.1

def grammar : Pass Request History Text :=
  ⟨Domain,Evidence,run,run_iff,progress⟩

theorem bound (x : Request) : (run x).length ≤ 2 := by
  rw [run,List.length_map]
  exact List.length_filter_le (signed x) [PastStems.Marker.snu,.sap]


/-! ## The finite component at pause

Only a surviving final as enters the ru grammar. The input spelling
is in internal SLP1. The result of each successful branch is in IAST.
An ill-formed transcription would eliminate the branch, so the singleton
result below also checks that no licensed pronunciation is lost. -/

def pause (v : Text) :=
  if v.reverse.take 2 = ['s','a'] then
    (Phonemes.slpToIAST? (String.mk v.dropLast.dropLast)).toList.flatMap fun b =>
      (Ru.grammar Ru.chosen).outputs {body := b}
  else (Phonemes.slpToIAST? (String.mk v)).toList

def words (x : Request) := (grammar.outputs x).flatMap pause

def expected (r : Reading) (n : Size) (m : PastStems.Marker) :=
  (if r = .pervade then "akṣ" else "takṣ") ++
  (if m = .sap then "a" else if n = .one then "ṇo" else "ṇu") ++
  (if n = .one then "ti" else "taḥ")

theorem at_rest (b : String) :
    (Ru.grammar Ru.chosen).outputs {body := b} = [b ++ "aḥ"] := by
  rw [Ru.actual,Ru.schedule]
  rfl

def phones (r : Reading) (n : Size) (m : PastStems.Marker) : B163.Stem :=
  let core : List Sound := (if r = .pervade then [] else [Sound.t]) ++ [Sound.a,.k,.«ṣ»]
  let middle : List Sound := if m = .sap then [Sound.a] else [.«ṇ»,if n = .one then .o else .u]
  (core ++ middle ++ [Sound.t]).map B163.Phone.listed

def tail : Size → Text
  | .one => ['i']
  | .two => ['a','s']

theorem pronounce {x : Request} {m : PastStems.Marker} (h : License x m) :
    (realize x m).2 =
      (Phonemes.slp (phones x.reading (size x) m)).data ++ tail (size x) := by
  have e (n : Size) : LostNasal.ending n = 't' :: tail n := by cases n <;> rfl
  have f (n : Size) : following n =
      {cls := .sarva,tin := true,text := 't' :: tail n,
       marks := if n = .one then [.p] else [.ng]} := by cases n <;> rfl
  rcases h.2 with rfl | ⟨rfl,_⟩ <;>
    simp only [realize,component,grade,trial,proposed,stem,e,f,placed,PastStems.trial,
      PastStems.execute,PastStems.shape,seed,show body .sap = ['a'] from rfl,
      show body .snu = ['n','u'] from rfl] <;>
    cases size x <;> cases x.reading <;> rfl

-- connects: Panini.Grammar.Phonemes | Panini.Whole.RuGrammar | paused | Recover the full pronunciation and apply the ru grammar exactly on the dual final as.
theorem paused (s : B163.Stem) (n : Size) :
    pause ((Phonemes.slp s).data ++ tail n) =
      [Integration.Nasal.spell s ++ (if n = .one then "i" else "aḥ")] := by
  cases n with
  | one =>
    have k : String.mk ((Phonemes.slp s).data ++ tail .one) =
        Phonemes.slp (s ++ [.listed .i]) := by
      simp [Phonemes.slp]
      rfl
    have no : ((Phonemes.slp s).data ++ tail .one).reverse.take 2 ≠ ['s','a'] := by
      simp [tail]
    rw [pause,if_neg no,k,Phonemes.slpToIAST?,Phonemes.slp_roundtrip,Option.map,
      Phonemes.spell_append]
    rfl
  | two =>
    have k : String.mk ((Phonemes.slp s).data ++ tail .two).dropLast.dropLast =
        Phonemes.slp s := by simp [tail]
    have yes : ((Phonemes.slp s).data ++ tail .two).reverse.take 2 = ['s','a'] := by
      simp [tail]
    rw [pause,if_pos yes,k,Phonemes.slpToIAST?,Phonemes.slp_roundtrip,Option.map,
      Option.toList_some,List.flatMap_cons,at_rest,List.flatMap_nil,List.append_nil]
    rfl

theorem continues {x : Request} {m : PastStems.Marker} (h : License x m) :
    pause (realize x m).2 = [expected x.reading (size x) m] := by
  rw [pronounce h,paused]
  rcases h.2 with rfl | ⟨rfl,_⟩ <;> cases size x <;> cases x.reading <;> rfl

theorem forms (x : Request) :
    words x = (menu x).map (expected x.reading (size x)) := by
  have all (ms : List PastStems.Marker) (ok : ∀ m ∈ ms, License x m) :
      ((ms.map (realize x)).map Prod.snd).flatMap pause =
        ms.map (expected x.reading (size x)) := by
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      rw [List.map_cons,List.map_cons,List.flatMap_cons,
        continues (ok m (by simp)),ih (fun k e => ok k (by simp [e]))]
      rfl
  exact all (menu x) fun m h => (menu_iff ..).mp h

def Language (x : Request) (y : String) :=
  Domain x ∧ (y = expected x.reading (size x) .sap ∨
    ((x.reading = .pervade ∨ x.reading = .thin) ∧ y = expected x.reading (size x) .snu))

theorem words_iff (x : Request) (y : String) : y ∈ words x ↔ Language x y := by
  rw [forms,List.mem_map]
  simp only [menu_iff,License,Language]
  constructor
  · rintro ⟨m,⟨d,rfl | ⟨rfl,e⟩⟩,rfl⟩
    · exact ⟨d,.inl rfl⟩
    · exact ⟨d,.inr ⟨e,rfl⟩⟩
  · rintro ⟨d,rfl | ⟨e,rfl⟩⟩
    · exact ⟨.sap,⟨d,.inl rfl⟩,rfl⟩
    · exact ⟨.snu,⟨d,.inr ⟨rfl,e⟩⟩,rfl⟩

/-- Fixed acyclic passes over a finite calendar and a two-element
pool. Each path retains precisely one output through transcription. -/
theorem bounded (x : Request) : (words x).length ≤ 2 := by
  rw [forms,List.length_map]
  simpa only [run,List.length_map] using bound x

theorem productive (x : Request) : Domain x ↔ ∃ y, y ∈ words x := by
  constructor
  · exact fun d => ⟨_,(words_iff ..).mpr ⟨d,.inl rfl⟩⟩
  · exact fun ⟨y,h⟩ => ((words_iff ..).mp h).1

theorem distinct (x : Request) : (words x).Nodup := by
  rw [forms,menu]
  have ne : expected x.reading (size x) .snu ≠ expected x.reading (size x) .sap := by
    cases x.reading <;> cases size x <;> decide
  cases h : signed x .snu <;> cases k : signed x .sap <;> simp [h,k,ne]

def sample (r : Reading) (k : Nat) : Request :=
  {reading := r,count := k,time := ⟨8,3,0,⟨7,some 1⟩,[]⟩}

theorem examples :
    words (sample .pervade 1) = ["akṣṇoti","akṣati"] ∧
    words (sample .pervade 2) = ["akṣṇutaḥ","akṣataḥ"] ∧
    words (sample .thin 1) = ["takṣṇoti","takṣati"] ∧
    words (sample .thin 2) = ["takṣṇutaḥ","takṣataḥ"] ∧
    words (sample .rebuke 1) = ["takṣati"] := by
  simp only [forms]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    let x := sample .thin 1
    "takṣṇoti" ∉ words {x with reading := .rebuke} ∧
    "takṣṇotaḥ" ∉ words {x with count := 2} ∧
    "takṣṇuti" ∉ words x ∧
    "takṣnoti" ∉ words x ∧
    words {x with occupied := some .sap} = [] ∧
    words {x with meaning := .object} = [] ∧
    words {x with meaning := .objectAgent} = [] ∧
    words {x with time := {x.time with now := 9}} = [] ∧
    words {x with count := 3} = [] := by
  dsimp only
  obtain ⟨_,_,a,b,c⟩ := examples
  change "takṣṇoti" ∉ words (sample .rebuke 1) ∧
    "takṣṇotaḥ" ∉ words (sample .thin 2) ∧ _
  rw [c,b,a]
  exact ⟨by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.DivStem
