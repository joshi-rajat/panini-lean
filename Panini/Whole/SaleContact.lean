import Panini.Whole.Pass
import Panini.Whole.RuFinish
import Panini.Certified.Sandhi
import Panini.Certified.KrtFormation
import Panini.Certified.VerbAlternation
import Panini.Certified.Absolutives
import Panini.Certified.ItMarkers
import Panini.Derivation.Markers

/-!
# A marked yat, its guṇa and the contact with surviving y

Two interfaces. The first takes a prepared, joined ec + y site, with the
lexical reading, identity of the affix occurrence (none for a non-affix)
and provenance of the vowel supplied. A nominal does not need a cause.
For a root the very affix responsible for o or au has to be present.
The exceptional e cases require yat. Even when the same sounds result,
a specific prohibition differs from absence of a positive instruction.

The second interface starts earlier, at ordinary object kṛtya selection.
Use unprefixed transitive kṣi (destruction), ji, krī, lū and pū in the
readings below. Pac tests the exclusion of a consonant-final base from
3.1.97. A list links already analysed paraphrases to an event and its
object. Distinct readings of one object can coexist. 'Offered' means
actually put forward in exchange. An ordinary need to buy is a different
reading. These readings are supplied, never inferred from the spelling.

Only this yat path is followed. No general competition among kṛtyas,
augment search, pitch, inflection or other sandhi is attempted. For the
Vedic cases the prepared interface assumes the additional apādāna use
of bhī or the analysis of pra-vī. It stops before feminine formation.
There is no added yūti or hradayyā provision.

Kāśikā, Nyāsa and Bālamanoramā on 6.1.79–83, in particular the
3.1.97 → 7.3.84 explanations of lavya, kṣayya and krayya, the
kṣeya/jeya and kreya contrasts and the conditions on bhayya and pravayyā.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.79.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.80.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.81.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.82.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.83.htm
-/

namespace Panini.Whole.SaleContact

open Batch Certified Derivation
open B008 (Phone oral)
open Sandhi (basic Letter)

inductive Edge where
  | e | o | ai | au
  deriving DecidableEq

def Edge.sound : Edge → Sound
  | .e => .e
  | .o => .o
  | .ai => .ai
  | .au => .au

structure Contact where
  left : String
  edge : Edge
  tail : String
  origin : B126.VowelOrigin
  occurrence : Option Nat
  suffix : Sandhi.Suffix := .other
  root : Sandhi.Root := .other
  sense : Sandhi.YatSense := .other
  vedic : Bool := false
  feminine : Bool := false
  preverbs : List Sandhi.Prefix := []

inductive Edit where
  | expand | veto | quiet
  deriving DecidableEq

def middle (vowel : Edge) (d : Edit) : B126.Form :=
  (if d = .expand then B126.ecExpansion vowel.sound else [.p vowel.sound]) ++ [.p .y]

def window (c : Contact) (d : Edit) : Sandhi.Window :=
  ⟨basic c.edge.sound,basic .y,true,(middle c.edge d).map Letter.ordinary⟩

def affixSite (c : Contact) (d : Edit) : Sandhi.AffixSite :=
  ⟨window c d,c.origin,c.occurrence⟩

def yatSite (c : Contact) : Sandhi.Yat :=
  ⟨window c .expand,c.root,c.suffix,c.sense,c.vedic,c.feminine,c.preverbs⟩

def exceptional (c : Contact) :=
  c.occurrence.isSome && c.origin != .nominal &&
    (Sandhi.yatRun Sandhi.possible (yatSite c) ||
     Sandhi.yatRun Sandhi.sale (yatSite c) ||
     Sandhi.yatRun Sandhi.specialYat (yatSite c))

def choose (c : Contact) : Edit :=
  if Sandhi.rootRestriction (affixSite c .veto) then .veto
  else if Sandhi.beforeY (affixSite c .expand) || exceptional c then .expand
  else .quiet

def write (c : Contact) (d : Edit) :=
  c.left ++ Ru.spell (middle c.edge d) ++ c.tail

/- Independent conditions for the three outcomes, with the sounds of
both positions specified in full, including the second y in ayy. -/

def Back (vowel : Edge) := vowel = .o ∨ vowel = .au

def Prevent (c : Contact) :=
  Back c.edge ∧ ∃ n k, c.occurrence = some n ∧ c.origin = .root k ∧ k ≠ some n

def VChange (c : Contact) :=
  Back c.edge ∧ ∃ n, c.occurrence = some n ∧
    (c.origin = .nominal ∨ c.origin = .root (some n))

def Named (c : Contact) :=
  ((c.root = .ksi ∨ c.root = .ji) ∧ c.sense = .possible) ∨
  (c.root = .kri ∧ c.sense = .forSale) ∨
  (c.vedic = true ∧ ((c.root = .bhi ∧ c.sense = .sourceOfFear) ∨
    (c.root = .vi ∧ c.feminine = true ∧ ∃ ps, c.preverbs = .pra :: ps)))

def YChange (c : Contact) :=
  c.occurrence ≠ none ∧ c.origin ≠ .nominal ∧ c.suffix = .yat ∧ c.edge = .e ∧ Named c

def extended : Edge → String
  | .e => "ayy" | .o => "avy" | .ai => "āyy" | .au => "āvy"

def unchanged : Edge → String
  | .e => "ey" | .o => "oy" | .ai => "aiy" | .au => "auy"

/-- The 6.1.78 series is inherited, but its own vowel condition never
licenses even one proposal at this consonantal site. -/
def NoDefault (vowel : Edge) :=
  ∀ z, ¬ Sandhi.BeforeVowel Sandhi.ecRows ⟨basic vowel.sound,basic .y,true,z⟩

theorem no_default (vowel : Edge) : NoDefault vowel := by
  intro z
  rw [← Sandhi.exactExpansion.iff_spec]
  have hy : Sandhi.ac (basic .y) = false := rfl
  simp [Sandhi.beforeVowel,Sandhi.replaceFirst,Sandhi.test,hy]

def Written (c : Contact) (d : Edit) (o : String) :=
  NoDefault c.edge ∧
    ((Prevent c ∧ d = .veto ∧ o = c.left ++ unchanged c.edge ++ c.tail) ∨
     ((VChange c ∨ YChange c) ∧ d = .expand ∧ o = c.left ++ extended c.edge ++ c.tail) ∨
     (¬ Prevent c ∧ ¬ (VChange c ∨ YChange c) ∧ d = .quiet ∧
       o = c.left ++ unchanged c.edge ++ c.tail))

private theorem maps_v (c : Contact) (d : Edit) :
    Sandhi.MapsTo (window c d) Sandhi.vantRows ↔ Back c.edge ∧ d = .expand := by
  cases h : c.edge <;> cases d <;>
    simp [Sandhi.MapsTo,Sandhi.vantRows,window,middle,Back,h,Edge.sound,
      B126.ecExpansion,basic,Sandhi.aa,Sandhi.Letter.base,B126.Phone.radical]

theorem before_y_iff (c : Contact) :
    Sandhi.beforeY (affixSite c .expand) = true ↔ VChange c := by
  rw [Sandhi.exactVant.iff_spec]
  simp only [Sandhi.BeforeY,affixSite,maps_v,Sandhi.Cause,VChange]
  simp [window,and_comm]

theorem veto_iff (c : Contact) :
    Sandhi.rootRestriction (affixSite c .veto) = true ↔ Prevent c := by
  rw [Sandhi.exactRootCause.iff_spec]
  simp only [Sandhi.RootRestriction,affixSite,maps_v]
  cases h : c.edge <;>
    simp [window,middle,Prevent,Back,h,Edge.sound,basic,Sandhi.Letter.base,
      B126.Phone.radical,exists_comm,and_comm,and_left_comm,and_assoc]

theorem exception_iff (c : Contact) : exceptional c = true ↔ YChange c := by
  simp only [exceptional,Bool.and_eq_true,Bool.or_eq_true,
    Sandhi.exactPossible.iff_spec,Sandhi.exactSale.iff_spec,Sandhi.exactVedicYat.iff_spec,
    Sandhi.YatSpec,Sandhi.Possible,Sandhi.Sale,Sandhi.SpecialYat,yatSite]
  cases h : c.edge <;>
    simp [h,window,middle,Edge.sound,B126.ecExpansion,Sandhi.yResult,basic,
      YChange,Named,← and_or_left,and_assoc]
  cases c.occurrence <;> simp [or_assoc,and_comm]

private theorem disjoint (c : Contact) (h : Prevent c) : ¬ (VChange c ∨ YChange c) := by
  rcases h with ⟨hb,n,k,hn,hk,ne⟩
  rintro (⟨_,m,hm,ho⟩|⟨_,_,_,he,_⟩)
  · have eq := Option.some.inj (hn.symm.trans hm)
    subst m
    simp [hk,ne] at ho
  · simp [Back,he] at hb

private theorem printed (c : Contact) (d : Edit) :
    write c d = c.left ++ (if d = .expand then extended c.edge else unchanged c.edge) ++ c.tail := by
  unfold write
  cases c.edge <;> cases d <;> rfl

theorem contact_iff (c : Contact) (d : Edit) (o : String) :
    d = choose c ∧ o = write c (choose c) ↔ Written c d o := by
  rw [printed]
  simp only [Written,no_default,true_and]
  have expand : (Sandhi.beforeY (affixSite c .expand) || exceptional c) = true ↔
      VChange c ∨ YChange c := by rw [Bool.or_eq_true,before_y_iff,exception_iff]
  unfold choose
  by_cases h : Prevent c
  · rw [if_pos ((veto_iff c).mpr h)]
    simp [h,disjoint c h]
  · rw [if_neg (mt (veto_iff c).mp h)]
    by_cases k : VChange c ∨ YChange c
    · rw [if_pos (expand.mpr k)]
      simp [h,k]
    · rw [if_neg (mt expand.mp k)]
      simp [h,k]

def realize : Pass Contact Edit String where
  accepts _ := True
  allows := Written
  run c := [(choose c,write c (choose c))]
  checked c d o := by simp only [List.mem_singleton,Prod.mk.injEq,contact_iff]
  progress c := by
    exact iff_of_true trivial ⟨_,_,(contact_iff c _ _).mp ⟨rfl,rfl⟩⟩

/-! ## From an object analysis through marked affix and grade -/

inductive Verb where
  | ksi | ji | kri | lu | pu | pac
  deriving DecidableEq

inductive Reading where
  | ordinary | possible | offered
  deriving DecidableEq

structure Request where
  verb : Verb
  event : Nat
  object : Nat
  links : List (Nat × Nat × Reading)
  occurrence : Nat
  role : KrtFormation.Role := .object

def choices : Verb → List Reading
  | .ksi | .ji => [.ordinary,.possible]
  | .kri => [.ordinary,.offered]
  | _ => [.ordinary]

def ReadingFits (v : Verb) (r : Reading) :=
  r = .ordinary ∨ ((v = .ksi ∨ v = .ji) ∧ r = .possible) ∨ (v = .kri ∧ r = .offered)

def Ground (x : Request) (r : Reading) :=
  x.role = .object ∧ x.verb ≠ .pac ∧ ReadingFits x.verb r ∧
    (x.event,x.object,r) ∈ x.links

def entry : Verb → KrtFormation.Input
  | .ksi => {key := "kṣi",sounds := [.c "k",.c "ṣ",.i]}
  | .ji => {key := "ji",sounds := [.c "j",.i]}
  | .kri => {key := "krī",sounds := [.c "k",.c "r",.longI]}
  | .lu => {key := "lū",sounds := [.c "l",.longU]}
  | .pu => {key := "pū",sounds := [.c "p",.longU]}
  | .pac => {key := "pac",sounds := [.c "p",.a,.c "c"]}

def stem : Verb → String
  | .ksi => "kṣ" | .ji => "j" | .kri => "kr"
  | .lu => "l" | .pu => "p" | .pac => "pa"

def locus (v : Verb) : Char :=
  match KrtFormation.last (entry v).sounds with
  | some .i => 'i'
  | some .longI => 'I'
  | some .longU => 'U'
  | _ => 'c'

def dental : Phone := .c (.stop .dental .voiceless)
def taught : List Phone := [.c .y, oral .a, dental]
def log := Markers.parse (.affix false false) taught
def pronounced := Markers.spell (Markers.audible log)
def designation : Absolutives.Designation :=
  {basis := .dhatoh, personal := none, markers := (Markers.spell (Markers.deleted log)).toList,
   out := [.ardhadhatuka]}

def instruction : ItMarkers.Site :=
  {domain := .affix false false,text := taught,pos := 2,span := [dental]}

def erasure : ItMarkers.Deletion :=
  ⟨(log.map Markers.Event.piece).map ItMarkers.block,Markers.audible log⟩

def intact :=
  ItMarkers.finalSpec instruction ∧ ItMarkers.deletionSpec erasure ∧
  Markers.source log = taught ∧ pronounced = "ya" ∧ designation.markers = ['t'] ∧
  Absolutives.RemainderSpec designation

theorem read_yat : intact :=
  ⟨(ItMarkers.exactFinal.iff_spec _).mp rfl,(ItMarkers.exactDeletion.iff_spec _).mp rfl,
   rfl,rfl,rfl,(Absolutives.exactRemainder.iff_spec _).mp rfl⟩

def proposal (x : Request) : KrtFormation.Query :=
  ⟨entry x.verb,KrtFormation.assemble (entry x.verb) x.role (Markers.spell taught)⟩

def gradeEdge (v : Verb) : Edge :=
  if B175.guna (locus v) == ['o'] then .o else .e

def grade (v : Verb) : VerbAlternation.Site :=
  {left := if v = .ksi then ['k','z'] else (stem v).toList
   trial := locus v, right := []
   a := {cls := if Absolutives.assigns designation .ardhadhatuka then .ardha else .other,
         text := pronounced.toList}
   out := (if v = .ksi then ['k','z'] else (stem v).toList) ++ [B175.code (gradeEdge v).sound]}

def issued (x : Request) :=
  KrtFormation.run KrtFormation.vowelYat (proposal x) &&
    ItMarkers.erase erasure && pronounced.toList.head? == some 'y' &&
    VerbAlternation.regularRun (grade x.verb)

theorem selected (x : Request) :
    KrtFormation.run KrtFormation.vowelYat (proposal x) = true ↔
      x.role = .object ∧ x.verb ≠ .pac := by
  rw [KrtFormation.exactVowel.iff_spec]
  simp only [proposal,← KrtFormation.vowel_iff,← KrtFormation.regular_iff]
  have h : Markers.spell taught = "yat" := rfl
  cases hv : x.verb <;>
    simp [entry,KrtFormation.last,KrtFormation.vocalic,KrtFormation.assemble,
      KrtFormation.ordinary,h]

theorem graded (v : Verb) (h : v ≠ .pac) : VerbAlternation.Regular (grade v) := by
  rw [← VerbAlternation.exactRegular.iff_spec]
  have a := (Absolutives.exactRemainder.iff_spec _).mpr read_yat.2.2.2.2.2
  change Absolutives.assigns designation .ardhadhatuka = true at a
  simp only [grade,a,if_true]
  cases v <;> first | rfl | contradiction

-- connects: Panini.Certified.KrtFormation | Panini.Certified.VerbAlternation | issued_iff | A full object yat proposal supplies the y-initial verbal suffix that grades the actual last segment of the same root.
theorem issued_iff (x : Request) : issued x = true ↔ x.role = .object ∧ x.verb ≠ .pac := by
  have h : pronounced.toList.head? = some 'y' := by rw [read_yat.2.2.2.1]; rfl
  simp only [issued,Bool.and_eq_true,selected,ItMarkers.exactDeletion.iff_spec,
    read_yat.2.1,beq_iff_eq,h,true_and,and_true,VerbAlternation.exactRegular.iff_spec]
  exact ⟨fun p => p.1,fun p => ⟨p,graded _ p.2⟩⟩

def lexeme : Verb → Sandhi.Root
  | .ksi => .ksi | .ji => .ji | .kri => .kri | _ => .other

def meaning : Reading → Sandhi.YatSense
  | .ordinary => .other | .possible => .possible | .offered => .forSale

def site (x : Request) (r : Reading) (vowel : Edge) (a : String) : Contact :=
  {left := stem x.verb,edge := vowel,tail := a,origin := .root (some x.occurrence),
   occurrence := some x.occurrence,suffix := .yat,root := lexeme x.verb,sense := meaning r}

def prepareSite (x : Request) (r : Reading) :=
  site x r (gradeEdge x.verb) (Markers.spell (Markers.audible log).tail)

def expected (x : Request) (r : Reading) :=
  site x r (if x.verb = .lu ∨ x.verb = .pu then .o else .e) "a"

def supported (x : Request) :=
  (choices x.verb).filter fun r => issued x && x.links.contains (x.event,x.object,r)

theorem supported_iff (x : Request) (r : Reading) : r ∈ supported x ↔ Ground x r := by
  have hr : r ∈ choices x.verb ↔ ReadingFits x.verb r := by
    cases x.verb <;> simp [choices,ReadingFits]
  simp [supported,Ground,hr,issued_iff,and_assoc,and_left_comm,and_comm]

def prepare : Pass Request Reading Contact where
  accepts x := ∃ r, Ground x r
  allows x r c := Ground x r ∧ c = expected x r
  run x := (supported x).map fun r => (r,prepareSite x r)
  checked x r c := by
    have ok : prepareSite x r = expected x r := by
      unfold prepareSite expected
      cases x.verb <;> rfl
    simp only [List.mem_map,Prod.mk.injEq,supported_iff]
    constructor
    · rintro ⟨a,h,ha,he⟩
      subst a
      exact ⟨h,he.symm.trans ok⟩
    · rintro ⟨h,he⟩
      exact ⟨r,h,rfl,ok.trans he.symm⟩
  progress x := by simp

def feeds : prepare.Feeds realize := fun _ _ _ _ => trivial

def derive := prepare.chain realize feeds

theorem trace_iff (x : Request) (r : Reading) (c : Contact) (d : Edit) (o : String) :
    ((r,c,d),o) ∈ derive.run x ↔ Ground x r ∧ c = expected x r ∧ Written c d o := by
  rw [derive.checked]
  exact and_assoc

/-- Independent full-stem criterion. The same ordinary reading can
produce either e-y or av-y depending on the underlying vowel. -/
def StemFor (v : Verb) (r : Reading) : String :=
  stem v ++ (if v = .lu ∨ v = .pu then "avya"
    else if r = .ordinary then "eya" else "ayya")

private theorem written_stem (x : Request) (r : Reading) (h : Ground x r) (o : String) :
    (∃ d, Written (expected x r) d o) ↔ o = StemFor x.verb r := by
  obtain ⟨_,hn,hf,_⟩ := h
  simp only [Written,no_default,true_and,expected,site]
  cases hv : x.verb <;> cases r <;>
    simp [hv,ReadingFits] at hn hf <;>
    simp [StemFor,Prevent,VChange,YChange,Back,Named,lexeme,meaning,extended,unchanged,stem]

-- connects: Panini.Certified.KrtFormation | Panini.Certified.Sandhi | complete | A single object reading selects marked yat, then the grade and linked intent determine whether the heard y is preceded by ay, av or e.
-- connects: Panini.Certified.VerbAlternation | Panini.Certified.Sandhi | complete | The selected affix causes the o of lū and pū and is still present at the 6.1.80 test, whereas e needs a lexical license.
theorem complete (x : Request) (o : String) :
    o ∈ derive.outputs x ↔ ∃ r, Ground x r ∧ o = StemFor x.verb r := by
  rw [Pass.realizes]
  change (∃ t : Reading × Contact × Edit,
      (Ground x t.1 ∧ t.2.1 = expected x t.1) ∧ Written t.2.1 t.2.2 o) ↔ _
  simp only [Prod.exists,and_assoc,exists_and_left,exists_eq_left]
  exact exists_congr fun r => and_congr_right fun h => written_stem x r h o

theorem progress (x : Request) (r : Reading) (h : Ground x r) :
    StemFor x.verb r ∈ derive.outputs x := (complete ..).mpr ⟨r,h,rfl⟩

theorem continued (x : Request) (r : Reading) (c : Contact) (h : (r,c) ∈ prepare.run x) :
    ∃ d o, ((r,c,d),o) ∈ derive.run x := prepare.continues realize feeds h

/-- The finite link search runs at most twice. Marking consumes three
phones, the grade has one site and every continuation emits one result. -/
theorem bound (x : Request) : (derive.run x).length ≤ 2 := by
  have n : (supported x).length ≤ 2 := by
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    cases x.verb <;> decide
  have one (xs : List (Reading × Contact)) :
      (xs.flatMap fun t =>
        (realize.run t.2).map fun p => ((t.1,t.2,p.1),p.2)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons y ys ih => simp only [List.flatMap_cons,List.length_append,ih,List.length_map,
        List.length_cons]; exact Nat.add_comm _ _
  rw [show (derive.run x).length = (prepare.run x).length from one _]
  simpa only [prepare,List.length_map] using n

/-- Inverse evidence for krayya, excluding ordinary purchasing even
when the event and object identifiers match. -/
theorem sale_iff (x : Request) :
    "krayya" ∈ derive.outputs x ↔ x.verb = .kri ∧ x.role = .object ∧
      (x.event,x.object,Reading.offered) ∈ x.links := by
  rw [complete]
  constructor
  · rintro ⟨r,⟨a,_,hf,link⟩,w⟩
    cases hv : x.verb <;> cases r <;>
      simp [hv,StemFor,stem,ReadingFits] at w hf <;> exact ⟨rfl,a,link⟩
  · rintro ⟨v,role,link⟩
    exact ⟨.offered,⟨role,by simp [v],by simp [v,ReadingFits],link⟩,by rw [v]; rfl⟩

private def market : Request :=
  {verb := .kri,event := 4,object := 9,links := [(4,9,.offered)],occurrence := 21}

example : derive.outputs market = ["krayya"] ∧
    derive.outputs {market with links := [(4,9,.ordinary)]} = ["kreya"] ∧
    derive.outputs {market with links := [(4,8,.offered),(5,9,.offered)]} = [] ∧
    derive.outputs {market with role := .agent} = [] ∧
    derive.outputs {market with links := [(4,9,.offered),(4,9,.ordinary),(4,9,.offered)]} =
      ["kreya","krayya"] := by decide

private def objectUse (v : Verb) (r : Reading) :=
  derive.outputs {market with verb := v,links := [(4,9,r)]}

example : objectUse .ksi .possible = ["kṣayya"] ∧ objectUse .ksi .ordinary = ["kṣeya"] ∧
    objectUse .ji .possible = ["jayya"] ∧ objectUse .ji .ordinary = ["jeya"] ∧
    objectUse .lu .ordinary = ["lavya"] ∧ objectUse .pu .ordinary = ["pavya"] ∧
    objectUse .pac .ordinary = [] ∧ objectUse .ji .offered = [] := by decide

private def longSite : Contact :=
  {left := "l",edge := .au,tail := "a",origin := .root (some 3),occurrence := some 3}

example : realize.run longSite = [(.expand,"lāvya")] ∧
    realize.run {longSite with occurrence := some 4} = [(.veto,"lauya")] ∧
    realize.run {longSite with occurrence := none} = [(.quiet,"lauya")] ∧
    realize.run {longSite with origin := .nominal,left := "n"} = [(.expand,"nāvya")] ∧
    realize.run {longSite with edge := .ai} = [(.quiet,"laiya")] := by decide

private def source : Contact :=
  {left := "bh",edge := .e,tail := "a",origin := .root (some 8),occurrence := some 8,
   suffix := .yat,root := .bhi,sense := .sourceOfFear,vedic := true}

example : realize.outputs source = ["bhayya"] ∧
    realize.outputs {source with vedic := false} = ["bheya"] ∧
    realize.outputs {source with suffix := .other} = ["bheya"] ∧
    realize.outputs {source with sense := .other} = ["bheya"] := by decide

private def feminine : Contact :=
  {source with left := "prav",root := .vi,sense := .other,preverbs := [.pra],feminine := true}

example : realize.outputs feminine = ["pravayya"] ∧
    realize.outputs {feminine with feminine := false} = ["praveya"] ∧
    realize.outputs {feminine with preverbs := [],left := "v"} = ["veya"] := by decide

end Panini.Whole.SaleContact
