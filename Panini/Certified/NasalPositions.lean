import Panini.Certified.Augments
import Panini.Certified.CompoundGender

/-!
# Which vowel is followed by n?

The Kāśikā [on 7.1](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/) treats num as an augment at the last
vowel of a stem, even when one or more consonants come after it.
A query supplies a stem with technical analyses and the next ending.
We calculate the full segmental stem immediately after the operation,
before assimilation, deletion or compensatory lengthening. The rules
give local instructions. Competing instructions act on the same input
and never imply that a second copy of n should be inserted.

All śivasūtra classes are decoded in the executable. Reference predicates
instead specify explicit sound sets. The equivalence proof for placement
uses the arbitrary decomposition into a prefix, a final vowel and zero or
more trailing consonants proved in Augments. No limit is placed on either
side of the site. Accents unrelated to the rule are outside the output.
-/
namespace Panini.Certified.NasalPositions
open Batch.B163
open CompoundGender (Query check check_iff)
open Augments (Ac Jhal Augmented num_ok)
open Sound Phone
local instance : Coe Sound Phone := ⟨Phone.listed⟩

theorem ac_ok (x : Phone) : vowel x = true ↔ Ac x := by
  cases x with
  | listed sym => cases sym <;> decide
  | _ => decide

theorem jhal_ok (x : Phone) : jhal x = true ↔ Jhal x := by
  cases x with
  | listed sym => cases sym <;> decide
  | _ => decide

def IkVowel (x : Phone) := x.base = i ∨ x.base = u ∨ x.base = «ṛ» ∨ x.base = «ḷ»

theorem ik_ok (x : Phone) : ik x = true ↔ IkVowel x := by
  simp [ik,IkVowel,show decode .i 2 = [i,u,«ṛ»,«ḷ»] from by decide]

def applyNum (go : Bool) (xs : Stem) :=
  if go && xs.any vowel then [num xs] else []

theorem applyNum_iff (go : Bool) (xs ys : Stem) :
    ys ∈ applyNum go xs ↔ go = true ∧ Augmented xs ys := by
  simp only [applyNum,List.mem_ite_nil_right,Bool.and_eq_true,List.mem_singleton,
    and_assoc,← num_ok]
  rw [eq_comm (a := ys) (b := num xs)]

/-! ### Marker, root and strong ending

The technical designation sarvanāmasthāna is inherited from 1.1.42–43.
It is supplied as the class of the actual following affix. The residual
classes include non-case affixes. A denominal or a form yielding a
denominal can be traced to a prior non-root. The ṛ marker of śatṛ is
one example of an uk marker. A root having an uk marker throughout is
distinguished from the special root añc. Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.70.htm
takes the n-deleted form. Hence a nasal retained by 6.4.30 never
triggers the insertion of a second one.
-/

inductive Kind where
  | nonRoot | fromNonRoot | anc (nasalLost : Bool) | yujJoin | yujMeditate | root
  deriving DecidableEq

inductive Morph where
  | strong | weakCase | other
  deriving DecidableEq

structure Source where
  sounds : Stem
  origin : Kind
  markers : List Sound
  compound : Bool
  following : Morph

abbrev STest := Query Source Stem

def ugit (x : Source) :=
  x.markers.any ((decode .u 2).contains ·)

def Ugit (x : Source) :=
  u ∈ x.markers ∨ «ṛ» ∈ x.markers ∨ «ḷ» ∈ x.markers

theorem ugit_ok (x : Source) : ugit x = true ↔ Ugit x := by
  simp [ugit,Ugit,List.any_eq_true,show decode .u 2 = [u,«ṛ»,«ḷ»] from by decide,
    and_or_left,exists_or]

def markerN (x : Source) :=
  applyNum (x.following == .strong &&
    (x.origin == .anc true || (ugit x && [.nonRoot,Kind.fromNonRoot].contains x.origin))) x.sounds

def MarkerN (q : STest) :=
  q.site.following = .strong ∧
  (q.site.origin = .anc true ∨
   (Ugit q.site ∧ (q.site.origin = .nonRoot ∨ q.site.origin = .fromNonRoot))) ∧
  Augmented q.site.sounds q.out

-- coverage: 7.1.70 | exactMarker | Insert n after the final vowel at a strong ending for añc after n-lopa or an uk-marked present or prior non-root.
-- reading: 7.1.70 | exactMarker | Nyāsa on añc after n-lopa and Kāśikā reading adhātoḥ to include the earlier non-root in the gomān derivation. General proposal before the śatṛ exceptions. | Current stem, origin and marker history, affix classification and proposed augmented stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactMarker : RuleExact "7.1.70" (check markerN) MarkerN := by
  let orig : Source := ⟨[g,o,m,a,t],.fromNonRoot,[u],false,.strong⟩
  refine ⟨?_,⟨⟨orig,[g,o,m,a,n,t]⟩,rfl⟩,
    ⟨⟨{orig with origin := .root},[g,o,m,a,n,t]⟩,rfl⟩⟩
  intro q
  simp [check_iff,markerN,MarkerN,applyNum_iff,ugit_ok,and_assoc]

theorem lossRequired (w : Stem) (marks : List Sound) (comp : Bool) :
    markerN ⟨w,.anc false,marks,comp,.strong⟩ = [] := by
  simp [markerN,applyNum]

theorem restored : markerN ⟨[p,r,aa,c],.anc true,[],false,.strong⟩ =
    [([p,r,aa,n,c] : Stem)] := by rfl

def yujN (x : Source) :=
  applyNum (x.following == .strong && !x.compound && x.origin == .yujJoin) x.sounds

def YujN (q : STest) :=
  q.site.origin = .yujJoin ∧ q.site.compound = false ∧
  q.site.following = .strong ∧ Augmented q.site.sounds q.out

-- coverage: 7.1.71 | exactYuj | Augment the independent joining root yuj at a strong ending, excluding the meditation root and compounds.
-- reading: 7.1.71 | exactYuj | Kāśikā interpretation of the pronunciation with i as picking out the root for joining. The root identity distinguishes the two homonyms. | Current segmental form, lexical root, compound analysis, following designation and proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactYuj : RuleExact "7.1.71" (check yujN) YujN := by
  let src : Source := ⟨[y,u,j],.yujJoin,[i],false,.strong⟩
  refine ⟨?_,⟨⟨src,[y,u,n,j]⟩,rfl⟩,
    ⟨⟨{src with origin := .yujMeditate,markers := []},[y,u,n,j]⟩,rfl⟩⟩
  intro q
  simp [check_iff,yujN,YujN,applyNum_iff,and_assoc,and_comm,and_left_comm]


/-! ### Neuter stems

The endings here carry their complete current sounds. An elided
ending does not supply an initial vowel. We keep the technical
strong class separate from visible sounds, so that śi can satisfy two
independent descriptions. Rule 72 is the sūtra's primary proposal.
The Kāśikā's additional prohibition on bahūrj is modeled as a
separate check in the same rule, using the lexical identity of
the final member and its modifier. The alternative proposal for
a different placement on that word is not taken.
-/

inductive Position where
  | direct | instrumental | dative | ablative | genitive | locative
  deriving DecidableEq

structure Environ where
  sounds : Stem
  neuter : Bool
  position : Option Position
  ending : Stem
  strong : Bool := false
  bahu : Bool := false
  urj : Bool := false

abbrev ETest := Query Environ Stem

def strongN (x : Environ) :=
  applyNum (x.neuter && x.strong && !(x.bahu && x.urj) &&
    x.sounds.getLast?.any (fun ph => jhal ph || vowel ph)) x.sounds

def StrongN (q : ETest) :=
  q.site.neuter = true ∧ q.site.strong = true ∧
  ¬ (q.site.bahu = true ∧ q.site.urj = true) ∧
  (∃ z, q.site.sounds.getLast? = some z ∧ (Jhal z ∨ Ac z)) ∧
  Augmented q.site.sounds q.out

theorem final_ok (xs : Stem) :
    xs.getLast?.any (fun ph => jhal ph || vowel ph) = true ↔
    ∃ z, xs.getLast? = some z ∧ (Jhal z ∨ Ac z) := by
  cases h : xs.getLast? <;> simp [Option.any,ac_ok,jhal_ok]

private def plural (w : Stem) : Environ := ⟨w,true,some .direct,[i],true,false,false⟩

-- coverage: 7.1.72 | exactStrong | Insert n after the last vowel in a neuter ending in jhal or ac at a strong ending, with the bahūrj exception.
-- reading: 7.1.72 | exactStrong | Kāśikā primary rule with the first supplementary prohibition on bahūrj rather than the alternative placement. Computed before 78 and 79. | Stem, neuter gender, strong ending designation, lexical analyses bahu as modifier and ūrj as head, proposed output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactStrong : RuleExact "7.1.72" (check strongN) StrongN := by
  let special := {plural [b,a,h,uu,r,j] with bahu := true,urj := true}
  refine ⟨?_,⟨⟨plural [p,a,y,a,s],[p,a,y,a,n,s]⟩,rfl⟩,
    ⟨⟨special,[b,a,h,uu,n,r,j]⟩,rfl⟩⟩
  intro q
  simp only [check_iff,strongN,StrongN,applyNum_iff,final_ok,and_assoc,Bool.and_eq_true, Bool.not_eq_true',← Bool.not_eq_true]

def vowelCase (x : Environ) :=
  x.position.isSome && x.ending.head?.any vowel

def VowelCase (x : Environ) :=
  (∃ k, x.position = some k) ∧ (∃ ph rest, x.ending = ph :: rest ∧ Ac ph)

theorem vowelCase_ok (x : Environ) : vowelCase x = true ↔ VowelCase x := by
  cases he : x.ending <;> cases hp : x.position <;>
    simp [vowelCase,VowelCase,hp,he,Option.any,ac_ok]

def endsIk (w : Stem) := w.getLast?.any ik

def EndsIk (w : Stem) := ∃ z, w.getLast? = some z ∧ IkVowel z

theorem endsIk_ok (xs : Stem) : endsIk xs = true ↔ EndsIk xs := by
  unfold endsIk EndsIk
  cases h : xs.getLast? <;> simp [Option.any,ik_ok]

def ikN (x : Environ) :=
  applyNum (x.neuter && endsIk x.sounds && vowelCase x) x.sounds

def IkN (q : ETest) :=
  q.site.neuter = true ∧ EndsIk q.site.sounds ∧ VowelCase q.site ∧
  Augmented q.site.sounds q.out

-- coverage: 7.1.73 | exactIk | Insert n after a neuter stem's final ik vowel at a case ending beginning with a vowel.
-- reading: 7.1.73 | exactIk | Kāśikā requiring a present initial vowel and an inflection. Local input before the Gālava option and competition with nuṭ. | Stem, neuter gender, case affiliation, actual affix sounds and proposed changed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactIk : RuleExact "7.1.73" (check ikN) IkN := by
  let f : Environ := {sounds := [t,r,a,p,u],neuter := true,position := some .dative,ending := [e]}
  refine ⟨?_,⟨⟨f,[t,r,a,p,u,n]⟩,rfl⟩,⟨⟨{f with ending := []},[t,r,a,p,u,n]⟩,rfl⟩⟩
  intro q
  simp [check_iff,ikN,IkN,applyNum_iff,endsIk_ok,vowelCase_ok,and_assoc]

theorem singlePlacement (q₁ q₂ : ETest) (hs : q₁.site = q₂.site)
    (h₁ : StrongN q₁) (h₂ : IkN q₂) : q₁.out = q₂.out := by
  have a₁ := ((num_ok _ _).mpr h₁.2.2.2.2).2
  have a₂ := ((num_ok _ _).mpr h₂.2.2.2).2
  rw [← a₁,hs,a₂]


def obliqueCase (x : Environ) :=
  vowelCase x && x.position != some .direct

def ObliqueCase (x : Environ) :=
  (x.position = some .instrumental ∨ x.position = some .dative ∨
   x.position = some .ablative ∨ x.position = some .genitive ∨ x.position = some .locative) ∧
  (∃ ph rest, x.ending = ph :: rest ∧ Ac ph)

theorem oblique_ok (x : Environ) : obliqueCase x = true ↔ ObliqueCase x := by
  simp only [obliqueCase,ObliqueCase,Bool.and_eq_true,vowelCase_ok,VowelCase]
  cases h : x.position with
  | none => simp
  | some k => cases k <;> simp

/-- A use cites the basis for naming its referent. For pīlu the tree
and its fruit have distinct grounds even though their names sound alike. -/
structure Common where
  stem : Environ
  ground : String
  masculineGrounds : List String
  school : School

structure Treatment where
  sounds : Stem
  asMasculine : Bool
  deriving DecidableEq

def masculine (x : Common) :=
  if x.school == .galava && x.stem.neuter && endsIk x.stem.sounds &&
      obliqueCase x.stem && x.masculineGrounds.contains x.ground
  then [Treatment.mk x.stem.sounds true] else []

def Galava (q : Query Common Treatment) :=
  q.site.school = .galava ∧ q.site.stem.neuter = true ∧ EndsIk q.site.stem.sounds ∧
  ObliqueCase q.site.stem ∧ q.site.ground ∈ q.site.masculineGrounds ∧
  q.out = ⟨q.site.stem.sounds,true⟩

-- coverage: 7.1.74 | exactGalava | Under Gālava retain the unshortened stem without num and assign masculine treatment to an ik-final neuter sharing a masculine usage in a vowel-initial oblique case.
-- reading: 7.1.74 | exactGalava | Kāśikā requires the same basis for the name. The alternative is selected by school. Later masculine case morphology and competing nuṭ are separate. | Stem before neuter shortening, technical ending and current sounds, gender, grounds of each use, selected school and proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactGalava : RuleExact "7.1.74" (check masculine) Galava := by
  let x : Common := ⟨{sounds := [g,r,aa,m,a,«ṇ»,ii],neuter := true,position := some .instrumental,ending := [aa]},"leader",["leader"],.galava⟩
  let f : Common := ⟨{sounds := [p,ii,l,u],neuter := true,position := some .dative,ending := [e]},"fruit",["tree"],.galava⟩
  refine ⟨?_,⟨⟨x,⟨x.stem.sounds,true⟩⟩,rfl⟩,⟨⟨f,⟨f.stem.sounds,true⟩⟩,rfl⟩⟩
  intro q
  simp [check_iff,masculine,Galava,List.mem_ite_nil_right,oblique_ok,endsIk_ok,and_assoc]

/-! ### The four final members

The lexical item is the final constituent, which can be an originally
neuter member of a non-neuter compound. A position marks only a new
udātta, counted from zero. The changes are evaluated before subsequent
vowel loss and reassignment of the accent. For the dual, the form of
the suffix itself can be empty. No general licensing is inferred
from the individual Vedic uses of an in 76.
-/

inductive Lexeme where
  | known (member : Four) | other (sounds : Stem)

structure EndingSite where
  left : Stem
  last : Lexeme
  position : Option Position
  ending : Stem
  vedic : Bool
  dual : Bool

def Lexeme.sounds : Lexeme → Stem
  | .known w => w.front ++ ([i] : Stem)
  | .other xs => xs

def EndingSite.env (x : EndingSite) : Environ :=
  {sounds := x.left ++ x.last.sounds,neuter := true,position := x.position,ending := x.ending}

def change (rule : EndingSite → Bool) (repl : Stem) (x : EndingSite) :=
  match x.last with
  | .known _ => if rule x then accented x.env.sounds repl else []
  | _ => []

def Changed (q : Query EndingSite Form) (repl : Stem) :=
  ∃ w, q.site.last = .known w ∧
    q.out = ⟨q.site.left ++ w.front ++ repl,some (q.site.left.length + w.front.length)⟩

theorem changed_iff (rule : EndingSite → Bool) (repl : Stem) (q : Query EndingSite Form) :
    check (change rule repl) q = true ↔ rule q.site = true ∧ Changed q repl := by
  cases h : q.site.last <;> simp [change,check_iff,h,List.mem_ite_nil_right,Changed,
    EndingSite.env,Lexeme.sounds,accented,← List.append_assoc]

-- coverage: 7.1.75 | exactAn | For asthi, dadhi, sakthi and akṣi as final constituents give an for i with udātta on a in a vowel-initial oblique case.
-- reading: 7.1.75 | exactAn | Kāśikā on tadanta including a non-neuter compound in which the last lexeme is neuter. Local an before elision of a, before more specific Vedic instructions. | Last lexical member, preceding stem sounds, case, surviving ending, proposed full stem and new accent position. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactAn : RuleExact "7.1.75" (check (change (fun x => obliqueCase x.env) [a,n]))
    (fun q => ObliqueCase q.site.env ∧ Changed q [a,n]) := by
  let z : EndingSite := ⟨[],.known .asthi,some .instrumental,[aa],false,false⟩
  refine ⟨?_,⟨⟨z,⟨[a,s,th,a,n],some 3⟩⟩,rfl⟩,⟨⟨z,⟨[a,s,th,a,n],some 0⟩⟩,rfl⟩⟩
  intro q
  simp [changed_iff,oblique_ok]

def dualVedic (x : EndingSite) := x.vedic && x.dual && x.position.isSome

-- coverage: 7.1.77 | exactDual | In the Vedic dual of the four stems substitute accented ī for final i in every case, independent of ending onset.
-- reading: 7.1.77 | exactDual | Kāśikā on the special dual substitute displacing num. The vowel and its new accent are realized on the original input. | Final neuter member, preceding sounds, register, case, number, current affix sounds and proposed stem with accent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactDual : RuleExact "7.1.77" (check (change dualVedic [ii]))
    (fun q => (q.site.vedic = true ∧ q.site.dual = true ∧ (∃ k, q.site.position = some k)) ∧
      Changed q [ii]) := by
  let z : EndingSite := ⟨[],.known .aksi,some .instrumental,[bh,y,aa,m],true,true⟩
  refine ⟨?_,⟨⟨z,⟨[a,k,«ṣ»,ii],some 3⟩⟩,rfl⟩,
    ⟨⟨{z with vedic := false},⟨[a,k,«ṣ»,ii],some 3⟩⟩,rfl⟩⟩
  intro q
  simp [changed_iff,dualVedic,Option.isSome_iff_exists,and_assoc]


/-! ### Present participles

At 78–79 the target of the prohibition or option is the earlier
strong-ending augment. In 80–81 the ending is instead the neuter
dual śī or the feminine nadī. A surviving vowel of the base or one
coalesced with śatṛ is distinguished from a vowel belonging solely
to the participle suffix. The theme is the actual surviving theme,
so that a deleted śap cannot trigger 81.
-/

inductive Next where
  | strong | shii | nadi | other
  deriving DecidableEq

inductive Junction where
  | separate | merged | suffixOnly
  deriving DecidableEq

structure Part where
  word : Stem
  satr : Bool
  abhyasta : Bool
  neuter : Bool
  right : Next
  theme : Theme
  boundary : Junction

abbrev PTest := Query Part Stem

def redup (x : Part) := x.abhyasta && x.satr && x.right == .strong
def Redup (x : Part) :=
  x.abhyasta = true ∧ x.satr = true ∧ x.right = .strong

theorem redup_ok (x : Part) : redup x = true ↔ Redup x := by
  simp [redup,Redup,and_assoc]

def keep (x : Part) :=
  if redup x && !x.neuter then [x.word] else []

private def dadat (neuter : Bool) : Part :=
  ⟨[d,a,d,a,t],true,true,neuter,.strong,.other,.suffixOnly⟩

-- coverage: 7.1.78 | exactNoN | Block strong-ending num of śatṛ after an abhyasta base, leaving the whole stem intact, with the neuter exception assigned to 79.
-- reading: 7.1.78 | exactNoN | Kāśikā interpreting the prohibition as concerning the earlier num and applying 79 as an exception. | Analyzed stem through śatṛ, abhyasta designation, gender, following ending and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactNoN : RuleExact "7.1.78" (check keep)
    (fun q => Redup q.site ∧ q.site.neuter = false ∧ q.out = q.site.word) := by
  refine ⟨?_,⟨⟨dadat false,[d,a,d,a,t]⟩,rfl⟩,⟨⟨dadat false,[d,a,d,a,n,t]⟩,rfl⟩⟩
  intro q
  simp [check_iff,keep,redup_ok,List.mem_ite_nil_right,and_assoc]

def optionN (test : Part → Bool) (x : Part) :=
  if test x then x.word :: applyNum true x.word else []

def Both (q : PTest) := q.out = q.site.word ∨ Augmented q.site.word q.out

theorem optionN_ok (test : Part → Bool) (q : PTest) :
    check (optionN test) q = true ↔ test q.site = true ∧ Both q := by
  simp [check_iff,optionN,List.mem_ite_nil_right,Both,applyNum_iff]

-- coverage: 7.1.79 | exactBoth | At a neuter strong ending, allow either retention or insertion of n after the last vowel of śatṛ following abhyasta.
-- reading: 7.1.79 | exactBoth | Kāśikā retaining abhyasta and śatṛ from 78, with an option for the neuter plural. | Current stem, participial suffix, abhyasta designation, gender, strong ending class and proposed output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactBoth : RuleExact "7.1.79" (check (optionN (fun x => redup x && x.neuter)))
    (fun q => Redup q.site ∧ q.site.neuter = true ∧ Both q) := by
  refine ⟨?_,⟨⟨dadat true,[d,a,d,a,n,t]⟩,rfl⟩,⟨⟨dadat true,[d,a,d,n,a,t]⟩,rfl⟩⟩
  intro q
  simp [optionN_ok,redup_ok,and_assoc]

def longI (x : Part) :=
  x.satr && x.boundary != .suffixOnly &&
  (x.word.dropLast.getLast?.any (fun ph => ph.base == .a)) &&
  [Next.shii,.nadi].contains x.right

def LongI (x : Part) :=
  x.satr = true ∧ (x.boundary = .merged ∨ x.boundary = .separate) ∧
  (∃ z, x.word.dropLast.getLast? = some z ∧ z.base = .a) ∧
  (x.right = .shii ∨ x.right = .nadi)

theorem longI_ok (x : Part) : longI x = true ↔ LongI x := by
  cases h : x.word.dropLast.getLast? <;> cases hb : x.boundary <;>
    simp [longI,LongI,h,hb,Option.any,and_assoc]

def specialTheme (x : Part) := [Theme.shap,.shyan].contains x.theme
def SpecialTheme (x : Part) := x.theme = .shap ∨ x.theme = .shyan

private def tuda : Part := ⟨[t,u,d,a,t],true,false,true,.shii,.sha,.merged⟩
private def paca : Part := ⟨[p,a,c,a,t],true,false,false,.nadi,.shap,.merged⟩

-- coverage: 7.1.80 | exactOption | Before śī or nadī allow both unchanged and n-augmented śatṛ after a or ā, reserving śap and śyan for 81.
-- reading: 7.1.80 | exactOption | Kāśikā component analysis. The participial t follows a vowel belonging to the base, including a coalesced one, never a from śatṛ alone. | Analyzed śatṛ-final stem or other morphological form, origin of preceding vowel, live theme, next suffix and proposed full result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactOption : RuleExact "7.1.80" (check (optionN (fun x => longI x && !specialTheme x)))
    (fun q => LongI q.site ∧ ¬ SpecialTheme q.site ∧ Both q) := by
  refine ⟨?_,⟨⟨tuda,[t,u,d,a,t]⟩,rfl⟩,⟨⟨paca,[p,a,c,a,t]⟩,rfl⟩⟩
  intro q
  cases h : q.site.theme <;> simp [optionN_ok,longI_ok,SpecialTheme,specialTheme,h]

def requireN (x : Part) := applyNum (longI x && specialTheme x) x.word

-- coverage: 7.1.81 | exactMandatory | After a of śap or śyan, śatṛ before śī or nadī requires n after the final vowel.
-- reading: 7.1.81 | exactMandatory | Kāśikā on nityam and Siddhāntakaumudī on the remnant of śatṛ. The ordinary unaugmented alternative is excluded. | Current participle, live theme, junction history, following designation and proposed complete stem. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.81.htm
theorem exactMandatory : RuleExact "7.1.81" (check requireN)
    (fun q => LongI q.site ∧ SpecialTheme q.site ∧ Augmented q.site.word q.out) := by
  refine ⟨?_,⟨⟨paca,[p,a,c,a,n,t]⟩,rfl⟩,⟨⟨paca,[p,a,c,a,t]⟩,rfl⟩⟩
  intro q
  simp [check_iff,requireN,applyNum_iff,longI_ok,specialTheme,SpecialTheme,and_assoc]


/-- The prior ā or a augment goes after u. It is the last vowel
when num is inserted. The beginning of an enclosing stem is free. -/
structure Ox where
  left : Stem
  last : String
  su : Bool
  address : Bool

def oxStem (x : Ox) :=
  x.left ++ insertAfterVowel (if x.address then (a : Phone) else aa) SuLexeme.anaduh.body

def oxN (x : Ox) :=
  applyNum (x.su && x.last == "anaḍuh") (oxStem x)

def OxN (q : Query Ox Stem) :=
  q.site.su = true ∧ q.site.last = "anaḍuh" ∧
  q.out = q.site.left ++ ([a,n,a,«ḍ»,u,if q.site.address then (a : Phone) else aa,n,h] : Stem)

-- coverage: 7.1.82 | exactOx | Insert n just before h after the ordinary ā or vocative a of anaḍuh at su, preserving any left member.
-- reading: 7.1.82 | exactOx | First Kāśikā interpretation applying the vowel augments before num, prior to glide formation and loss of h. | Lexical final member, prior sounds, affix identity, vocative usage and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactOx : RuleExact "7.1.82" (check oxN) OxN := by
  refine ⟨?_,⟨⟨⟨[],"anaḍuh",true,true⟩,[a,n,a,«ḍ»,u,a,n,h]⟩,rfl⟩,
    ⟨⟨⟨[],"anaḍuh",true,true⟩,[a,n,a,«ḍ»,u,aa,n,h]⟩,rfl⟩⟩
  intro q
  let v : Phone := if q.site.address then (a : Phone) else aa
  have hv : vowel v = true := by unfold v; split <;> rfl
  have he : oxStem q.site = (q.site.left ++ ([a,n,a,«ḍ»,u] : Stem)) ++ v :: [h] := by
    rw [List.append_assoc]
    rfl
  have ne : num (oxStem q.site) =
      q.site.left ++ ([a,n,a,«ḍ»,u,v,n,h] : Stem) := by
    rw [he,num_at_last_vowel _ _ _ hv (by rfl),List.append_assoc]
    rfl
  have ve : (oxStem q.site).any vowel = true := by simp [he,List.any_append,hv]
  simp [check_iff,oxN,applyNum,ve,ne,OxN,v,List.mem_ite_nil_right,and_assoc]

/-! ### Other substitutions in this pāda

The result of replacing ktvā identifies the new suffix as well as
its sounds. The initial l and final p of lyap are markers. The
independent rule inserting t in some bases is not part of that suffix.
-/

inductive LeftMember where
  | none | negative | indeclinable (name : String) | declined (name : String)
  deriving DecidableEq

structure Compound where
  member : LeftMember
  finalConstituent : Bool
  suffix : String

def absolutive (x : Compound) :=
  if x.finalConstituent && x.suffix == "ktvā" then
    match x.member with
    | .indeclinable _ => [("lyap",([y,a] : Stem))]
    | _ => []
  else []

def Lyap (q : Query Compound (String × Stem)) :=
  q.site.suffix = "ktvā" ∧ q.site.finalConstituent = true ∧
  (∃ name, q.site.member = .indeclinable name) ∧ q.out = ("lyap",([y,a] : Stem))

-- coverage: 7.1.37 | exactLyap | Replace ktvā at the end of a compound by lyap, with audible ya, if its first member is an indeclinable other than nañ.
-- reading: 7.1.37 | exactLyap | Kāśikā second analysis taking the compound as ending in ktvā. Applies as the normal replacement before the further Vedic allowance of 38. | Analysis of the compound and preceding member, constituent position, current suffix, proposed suffix identity and sounds. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.37.htm
theorem exactLyap : RuleExact "7.1.37" (check absolutive) Lyap := by
  refine ⟨?_,⟨⟨⟨.indeclinable "pra",true,"ktvā"⟩,("lyap",([y,a] : Stem))⟩,rfl⟩,
    ⟨⟨⟨.negative,true,"ktvā"⟩,("lyap",([y,a] : Stem))⟩,rfl⟩⟩
  intro q
  cases hm : q.site.member <;>
    simp [check_iff,absolutive,Lyap,hm,List.mem_ite_nil_right,and_comm,and_left_comm,and_assoc]

inductive Root where
  | yaj | drinkPa | desireIs | other
  deriving DecidableEq

structure Gerund where
  root : Root
  stem : Stem
  ktva : Bool
  vedic : Bool

def inam (x : Gerund) : List Stem :=
  if x.vedic && x.ktva &&
      ((x.root == .yaj && x.stem == ([i,«ṣ»,«ṭ»,v,aa] : Stem)) ||
       (x.root == .drinkPa && x.stem == ([p,ii,t,v,aa] : Stem)))
  then [x.stem.dropLast ++ ([ii,n,a,m] : Stem)] else []

def Inam (q : Query Gerund Stem) :=
  q.site.vedic = true ∧ q.site.ktva = true ∧
  ((q.site.root = .yaj ∧ q.site.stem = ([i,«ṣ»,«ṭ»,v,aa] : Stem) ∧ q.out = ([i,«ṣ»,«ṭ»,v,ii,n,a,m] : Stem)) ∨
   (q.site.root = .drinkPa ∧ q.site.stem = ([p,ii,t,v,aa] : Stem) ∧ q.out = ([p,ii,t,v,ii,n,a,m] : Stem)))

-- coverage: 7.1.48 | exactInam | In Vedic usage replace final ā of iṣṭvā from yaj or pītvā from drinking pā by īnam, leaving the rest of the gerund intact.
-- reading: 7.1.48 | exactInam | Kāśikā and Nyāsa on the particular stipulation and inclusion of pītvīnam by ca. Output is the stipulated form at this step. | Root identity, analyzed gerund in the target constituent, ktvā identity, register and proposed changed gerund. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.48.htm
theorem exactInam : RuleExact "7.1.48" (check inam) Inam := by
  let form : Gerund := ⟨.drinkPa,[p,ii,t,v,aa],true,true⟩
  refine ⟨?_,⟨⟨form,[p,ii,t,v,ii,n,a,m]⟩,rfl⟩,
    ⟨⟨{form with vedic := false},[p,ii,t,v,ii,n,a,m]⟩,rfl⟩⟩
  intro q
  by_cases h₁ : q.site.stem = ([i,«ṣ»,«ṭ»,v,aa] : Stem)
  · simp [check_iff,inam,Inam,List.mem_ite_nil_right,h₁,and_assoc]
  · by_cases h₂ : q.site.stem = ([p,ii,t,v,aa] : Stem) <;>
      simp [check_iff,inam,Inam,List.mem_ite_nil_right,h₁,h₂,and_assoc]


/-- The homograph from the root of desire does not instantiate
the stipulation about yaj even when iṭ was declined under 7.2.48. -/
theorem homograph :
    inam ⟨.desireIs,[i,«ṣ»,«ṭ»,v,aa],true,true⟩ = [] ∧
    inam ⟨.yaj,[i,«ṣ»,«ṭ»,v,aa],true,true⟩ = [([i,«ṣ»,«ṭ»,v,ii,n,a,m] : Stem)] := by
  exact ⟨rfl,rfl⟩

/-- The nominal base for kyac is the constituent under analysis.
The output includes every original sound and the two sounds of asuk
before vowel junction. -/
inductive Motive where | mating | craving | other
  deriving DecidableEq

structure Want where
  base : String
  self : Bool
  purpose : Motive
  affix : String

def asuk (x : Want) :=
  if x.self && x.affix == "kyac" && (match x.purpose with
    | .mating => ["aśva","vṛṣa"].contains x.base
    | .craving => ["kṣīra","lavaṇa"].contains x.base
    | _ => false)
  then [x.base.push 'a' |>.push 's'] else []

def Asuk (q : Query Want String) :=
  q.site.self = true ∧ q.site.affix = "kyac" ∧
  (((q.site.base = "aśva" ∨ q.site.base = "vṛṣa") ∧ q.site.purpose = .mating) ∨
    ((q.site.base = "kṣīra" ∨ q.site.base = "lavaṇa") ∧ q.site.purpose = .craving)) ∧
    q.out = q.site.base ++ "as"

-- coverage: 7.1.51 | exactAsuk | Add as before kyac to aśva or vṛṣa in mating desire, and kṣīra or lavaṇa in intense craving, in each case for oneself.
-- reading: 7.1.51 | exactAsuk | Kāśikā first restricted account using the two supplementary senses. Both registers, output prior to the independent treatment of adjacent vowels. | Nominal stem selected by the construction, beneficiary, kind of desire, suffix identity and proposed augmented constituent. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.51.htm
theorem exactAsuk : RuleExact "7.1.51" (check asuk) Asuk := by
  refine ⟨?_,⟨⟨⟨"kṣīra",true,.craving,"kyac"⟩,"kṣīraas"⟩,rfl⟩,
    ⟨⟨⟨"kṣīra",true,.other,"kyac"⟩,"kṣīraas"⟩,rfl⟩⟩
  intro q
  have he (w : String) : (w.push 'a').push 's' = w ++ "as" := by
    cases w with
    | mk xs => change String.mk ((xs ++ ['a']) ++ ['s']) = String.mk (xs ++ ['a','s'])
               rw [List.append_assoc]
               rfl
  cases hp : q.site.purpose <;>
    simp [check_iff,asuk,Asuk,List.mem_ite_nil_right,hp,he,and_assoc]

inductive Am where
  | genitivePlural | locativeSingular | periphrastic | other
  deriving DecidableEq

structure Three where
  stem : Stem
  numeral : Bool
  following : Am

def traya (x : Three) : List Stem :=
  if x.numeral && x.following == .genitivePlural && x.stem == ([t,r,i] : Stem)
  then [x.stem.dropLast ++ ([a,y,a] : Stem)] else []

def Traya (q : Query Three Stem) :=
  q.site.numeral = true ∧ q.site.following = .genitivePlural ∧
  q.site.stem = ([t,r,i] : Stem) ∧ q.out = ([t,r,a,y,a] : Stem)

-- coverage: 7.1.53 | exactTraya | Change the numeral tri to traya before genitive plural ām, excluding other affixes of the same sound.
-- reading: 7.1.53 | exactTraya | Kāśikā continuing the specific ām of 52. General prescription before the supplementary Vedic variants and before nuṭ. | Numeral identity, sounds of the active base, morphological ending and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactTraya : RuleExact "7.1.53" (check traya) Traya := by
  let x : Three := ⟨[t,r,i],true,.genitivePlural⟩
  refine ⟨?_,⟨⟨x,[t,r,a,y,a]⟩,rfl⟩,⟨⟨{x with following := .locativeSingular},[t,r,a,y,a]⟩,rfl⟩⟩
  intro q
  by_cases hs : q.site.stem = ([t,r,i] : Stem) <;>
    simp [check_iff,traya,Traya,hs,List.mem_ite_nil_right,and_assoc]

end Panini.Certified.NasalPositions
