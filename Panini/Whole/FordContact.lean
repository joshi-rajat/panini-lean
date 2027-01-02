import Panini.Whole.SightSentence
import Panini.Whole.GomatiWord
import Panini.Certified.Hiatus
import Panini.Certified.Sandhi
import Panini.Certified.Sibilants
import Panini.Certified.Consonants

/-!
# What survives the two joins of gomatī + avatāram + paśyati?

The inputs are already inflected. We take ordinary unprotracted, unmarked
singular -atī, an independent object with initial short a and final am,
and a verb beginning pa. The initial a represents one short vowel, even
in formal tests with arbitrary opaque material following it. The parser
checks the exposed characters, not morphological or lexical well-formedness.
In particular, a final ī known to be pragṛhya would need a different join.

Use the Kāśikā readings in Certified.Hiatus, Sandhi, Sibilants and
Consonants. At ī + a we take the union of ordinary release to yaṇ
and Śākalya's shortened hiatus (6.1.127). On release, y has t on
its left, precluding the weakening and loss after a. The new ty
cluster allows either one t or two under unrestricted 8.4.47.
On the shortened route the following i is a vowel and the cluster
never forms. This union does not assign every option to one teacher.

Both routes leave the entire object and following verb in place.
We apply the same word-final m rule and both anusvāra options to
each route. No choice at that contact is tied to a school in the
cited local rules. Only new junctions and the resulting ty cluster
are in scope. No further internal edits, recitation, accent, Vedic
supplements or special lexical protections are modeled.
Only t is tested for doubling. We omit supplementary doubling of y
(yaṇo mayaḥ) and do not restart doubling after nasal assimilation.
See the Nyāsa on 1.1.58 and the discussion at 8.4.47.
-/

namespace Panini.Whole.FordContact
open Certified
open Batch.B200 (Segment)
open Gomati (Item)

inductive Route where
  | glide | apart
  deriving DecidableEq

open Hiatus in
def kept (marked : Bool) : Site :=
  {c := hold longI (lit .a), pragrhya := marked}

open Hiatus in
def proposal (marked : Bool) (r : Route) : Sakala :=
  let out := match r with
    | .glide => Edit.release longI (lit .a)
    | .apart => Edit.protect (lit .i) (lit .a)
  {s := {kept marked with c := {x := longI, y := lit .a, out}}}

open Sandhi in
def change (o : List Letter) : Window := ⟨ii,basic .a,true,o⟩

open Sibilants in
def afterY (o : Pieces) : Glide :=
  {c := {x := lit .y, y := lit .a, before := [lit .t], out := o}}

def Glide :=
  Sandhi.BeforeVowel Sandhi.yanRows (change [Sandhi.basic .y,Sandhi.basic .a]) ∧
  (∀ o, ¬Sandhi.Homogeneous (change o)) ∧
  ∀ o, ¬Sibilants.LightSpec (afterY o) ∧ ¬Sibilants.SakalyaSpec (afterY o)

theorem glide_iff :
    Sandhi.beforeVowel Sandhi.yan (change [Sandhi.basic .y,Sandhi.basic .a]) = true ↔
    Glide := by
  rw [Sandhi.exactGlide.iff_spec]
  refine ⟨fun y => ⟨y,?_,?_⟩,fun g => g.1⟩
  · intro o
    rw [← Sandhi.exactHomogeneous.iff_spec]
    exact Bool.false_ne_true
  · intro o
    rw [← Sibilants.exactLight.iff_spec,← Sibilants.exactSakalya.iff_spec]
    exact ⟨Bool.false_ne_true,Bool.false_ne_true⟩

def following : Route → Sound
  | .glide => .y
  | .apart => .i

def cluster (r : Route) (twice : Bool) : Consonants.CopySite :=
  {left := [some .a], sound := .t, right := [some (following r),some .a],
   teacher := if r = .glide then .unrestricted else .sakalya,
   replacement := if twice then [(.t,false),(.t,false)] else [(.t,false)]}

def Front (marked : Bool) (r : Route) (twice : Bool) :=
  ¬Hiatus.ProtectionSpec (kept marked) ∧
  Hiatus.DifferentSpec (proposal marked r) ∧
  (r = .glide → Glide) ∧
  (Consonants.Double Consonants.Direct (cluster r twice) ∨
    (¬Consonants.Direct (cluster r twice) ∧ twice = false))

def attempt (marked : Bool) (r : Route) (twice : Bool) :=
  !Hiatus.protection (kept marked) && Hiatus.different (proposal marked r) &&
  (r != .glide || Sandhi.beforeVowel Sandhi.yan (change [Sandhi.basic .y,Sandhi.basic .a])) &&
  (Consonants.offer Consonants.directSite (cluster r twice) ||
    (!Consonants.directSite (cluster r twice) && !twice))

private theorem direct (r : Route) (b : Bool) :
    Consonants.directSite (cluster r b) = true ↔ Consonants.Direct (cluster r b) := by
  cases r <;> simp [Consonants.Direct,Consonants.Copyable,cluster,following] <;> rfl

-- connects: Panini.Certified.Hiatus | Panini.Certified.Consonants | front_iff | The outcome at ī plus a determines whether the preceding t can double.
theorem front_iff (m : Bool) (r : Route) (b : Bool) :
    attempt m r b = true ↔ Front m r b := by
  simp only [attempt,Front,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,Hiatus.exactProtection.iff_spec,Hiatus.exactDifferent.iff_spec,
    glide_iff,Consonants.exactBeforeNonvowel.iff_spec,direct,and_assoc]
  cases r <;> simp

theorem possibilities (m : Bool) (r : Route) (b : Bool) :
    Front m r b ↔ m = false ∧ (r = .glide ∨ b = false) := by
  rw [← front_iff]
  cases m <;> cases r <;> cases b <;> decide +kernel

abbrev Reading := Route × Bool

def choices : List Reading :=
  [(.glide,false),(.glide,true),(.apart,false),(.apart,true)].filter
    (fun p => attempt false p.1 p.2)

theorem choices_iff (r : Route) (b : Bool) :
    (r,b) ∈ choices ↔ Front false r b := by
  rw [choices,List.mem_filter,front_iff]
  exact and_iff_right (by cases r <;> cases b <;> decide)

open Sibilants in
def finalM := propose (lit .m) (lit .p) .anusvara

def labial (n : Segment) : Consonants.NasalSite := ⟨.anusvara,.p,true,true,n⟩

def Nasal (n : Segment) :=
  Sibilants.FinalMSpec finalM ∧ Consonants.nasalSpec (labial n) ∧
    Consonants.wordNasalSpec (labial n)

def nasals : List Segment :=
  if Sibilants.finalM finalM then
    (Consonants.nasalPaths (labial .anusvara)).filter fun n => Consonants.wordNasal (labial n)
  else []

theorem nasals_iff (n : Segment) : n ∈ nasals ↔ Nasal n := by
  rw [nasals,List.mem_ite_nil_right,List.mem_filter,Nasal,Sibilants.exactFinalM.iff_spec,
    Consonants.exactFinalAnusvara.iff_spec,← Consonants.exactAnusvara.iff_spec]
  exact and_congr_right fun _ => and_congr_left' List.contains_iff_mem.symm

theorem labials (n : Segment) : Nasal n ↔ n = .anusvara ∨ n = .bare .m := by
  rw [← nasals_iff,show nasals = [.anusvara,.bare .m] from rfl]
  simp

def letter : Segment → Char
  | .anusvara => 'ṃ'
  | .bare .m => 'm'
  | _ => '?'

/-! ## Slicing the three actual citation strings -/

def fits (w : Sight.Sentence) :=
  ['a','t','ī'].isSuffixOf w.1.data && ['a','m'].isSuffixOf w.2.1.data &&
    w.2.1.data.head? == some 'a' && ['p','a'].isPrefixOf w.2.2.data

def Cut (w : Sight.Sentence) (l b t : List Char) :=
  w.1.data = l ++ ['a','t','ī'] ∧ w.2.1.data = b ++ ['a','m'] ∧
    w.2.1.data.head? = some 'a' ∧ w.2.2.data = 'p' :: 'a' :: t

theorem fits_iff (w : Sight.Sentence) :
    fits w = true ↔ ∃ l b t, Cut w l b t := by
  simp only [fits,Bool.and_eq_true,List.isSuffixOf_iff_suffix,List.IsSuffix,
    beq_iff_eq,List.isPrefixOf_iff_prefix,List.IsPrefix]
  constructor
  · rintro ⟨⟨⟨⟨l,u⟩,⟨b,v⟩⟩,a⟩,t,p⟩
    exact ⟨l,b,t,u.symm,v.symm,a,p.symm⟩
  · rintro ⟨l,b,t,u,v,a,p⟩
    exact ⟨⟨⟨⟨l,u.symm⟩,⟨b,v.symm⟩⟩,a⟩,t,p.symm⟩

def bridge (r : Route) (twice : Bool) : List Char :=
  (if twice then ['t','t'] else ['t']) ++ [if r = .glide then 'y' else 'i']

def join (w : Sight.Sentence) : List String :=
  if fits w then
    choices.flatMap fun q => nasals.map fun n =>
      String.mk (w.1.data.dropLast.dropLast ++ (bridge q.1 q.2 ++
        (w.2.1.data.dropLast ++ letter n :: w.2.2.data)))
  else []

def Spelling (l b t : List Char) (z : String) :=
  ∃ r twice n, Front false r twice ∧ Nasal n ∧
    z.data = (l ++ ['a']) ++ (bridge r twice ++
      (b ++ ['a',letter n,'p','a'] ++ t))

def Derives (w : Sight.Sentence) (z : String) :=
  ∃ l b t, Cut w l b t ∧ Spelling l b t z

private theorem fixed (w : Sight.Sentence) (z : String) (l b t : List Char)
    (h : Cut w l b t) : z ∈ join w ↔ Spelling l b t z := by
  have k := (fits_iff _).mpr ⟨l,b,t,h⟩
  obtain ⟨u,v,_,p⟩ := h
  simp only [join,k,if_true,List.mem_flatMap,Prod.exists,choices_iff,List.mem_map,
    nasals_iff,u,v,p,List.dropLast_append_of_ne_nil (by decide : ['a','t','ī'] ≠ []),
    List.dropLast_append_of_ne_nil (by decide : ['a','t'] ≠ []),
    List.dropLast_append_of_ne_nil (by decide : ['a','m'] ≠ [])]
  have a : ['a','t','ī'].dropLast = ['a','t'] := rfl
  simp only [a,List.dropLast_append_of_ne_nil (by decide : ['a','t'] ≠ []),
    show ['a','t'].dropLast = ['a'] from rfl,show ['a','m'].dropLast = ['a'] from rfl,
    List.append_assoc,List.cons_append,List.nil_append]
  constructor
  · rintro ⟨r,d,f,n,m,rfl⟩
    exact ⟨r,d,n,f,m,by simp [List.append_assoc]⟩
  · rintro ⟨r,d,n,f,m,e⟩
    exact ⟨r,d,f,n,m,String.ext (by simpa [List.append_assoc] using e.symm)⟩

-- connects: Panini.Certified.Sandhi | Panini.Certified.Consonants | join_iff | Shortened hiatus or yaṇ determines the t cluster while the object still supplies its m to the p contact.
theorem join_iff (w : Sight.Sentence) (z : String) :
    z ∈ join w ↔ Derives w z := by
  constructor
  · intro g
    have f := (List.mem_ite_nil_right.mp (show z ∈ join w from g)).1
    obtain ⟨l,b,t,c⟩ := (fits_iff w).mp f
    exact ⟨l,b,t,c,(fixed w z l b t c).mp g⟩
  · rintro ⟨l,b,t,c,s⟩
    exact (fixed w z l b t c).mpr s

def Surface (i : Gomati.Item) (z : String) : Prop :=
  Derives (i.expected,"avatāram","paśyati") z

theorem joined (i : Gomati.Item) (z : String) :
    z ∈ join (i.expected,"avatāram","paśyati") ↔ Surface i z :=
  join_iff _ _

/-! ## Recovering an arbitrary accusative base

The subjects are distinguished by their first sound. Once that is known
we can skip up to the original t, distinguish t from tt directly and
remove just one more character (i or y). The right edge has fixed width
for either nasal. The final membership check validates the guessed split.
-/

def initial : Item → List Char
  | .cow => "gom".data
  | .tree => "vṛkṣav".data
  | .barley => "yavam".data

theorem citation (i : Item) : i.expected.data = initial i ++ ['a','t','ī'] := by
  cases i <;> rfl

def split (cs : List Char) : Item × List Char :=
  let i : Item := match cs.head? with
    | some 'v' => .tree
    | some 'y' => .barley
    | _ => .cow
  let s := cs.drop (initial i ++ ['a']).length
  (i,s.drop (if s.take 2 == ['t','t'] then 3 else 2))

theorem split_inverse (i : Item) (r : Route) (d : Bool) (cs : List Char) :
    split ((initial i ++ ['a']) ++ (bridge r d ++ cs)) = (i,cs) := by
  cases i <;> cases r <;> cases d <;> rfl

def base (cs : List Char) := String.mk ((cs.reverse.drop ("paśyati".data.length + 2)).reverse)

theorem base_inverse (b : String) (n : Char) :
    base (b.data ++ ['a',n,'p','a'] ++ "śyati".data) = b := by
  rw [List.append_assoc,base,List.reverse_append,
    show "paśyati".data.length + 2 = (['a',n,'p','a'] ++ "śyati".data).reverse.length from rfl,
    List.drop_left,List.reverse_reverse]

def recover (z : String) : Item × String :=
  let (i,t) := split z.data
  (i,base t)

theorem object_iff (i : Item) (b z : String) :
    z ∈ join (i.expected,b ++ "am","paśyati") ↔
    (b ++ "am").data.head? = some 'a' ∧ Spelling (initial i) b.data "śyati".data z := by
  have obj : (b ++ "am").data = b.data ++ ['a','m'] := rfl
  constructor
  · intro h
    obtain ⟨l,u,t,⟨a,c,e,f⟩,g⟩ := (join_iff ..).mp h
    obtain rfl : initial i = l := List.append_cancel_right ((citation i).symm.trans a)
    obtain rfl : b.data = u := List.append_cancel_right (obj.symm.trans c)
    obtain rfl : "śyati".data = t := List.append_cancel_left
      (show ['p','a'] ++ "śyati".data = ['p','a'] ++ t from f)
    exact ⟨e,g⟩
  · rintro ⟨h,g⟩
    exact (join_iff ..).mpr ⟨_,_,_,⟨citation i,obj,h,rfl⟩,g⟩

theorem accepts (i : Item) (b : String) :
    (∃ z, z ∈ join (i.expected,b ++ "am","paśyati")) ↔
    (b ++ "am").data.head? = some 'a' := by
  constructor
  · rintro ⟨_,g⟩
    exact ((object_iff ..).mp g).1
  · intro h
    refine ⟨String.mk _,(object_iff ..).mpr ⟨h,.glide,false,.anusvara,?_,?_,rfl⟩⟩
    · exact (possibilities ..).mpr ⟨rfl,.inl rfl⟩
    · exact (labials _).mpr (.inl rfl)

theorem inverse {i : Item} {b z : String}
    (h : z ∈ join (i.expected,b ++ "am","paśyati")) : recover z = (i,b) := by
  obtain ⟨_,r,d,n,_,_,e⟩ := (object_iff ..).mp h
  rw [recover,e,split_inverse]
  exact Prod.ext rfl (base_inverse ..)

def read (z : String) : Option (Item × String) :=
  let (i,b) := recover z
  if (join (i.expected,b ++ "am","paśyati")).contains z then some (i,b) else none

theorem reader (z : String) (i : Item) (b : String) :
    read z = some (i,b) ↔ z ∈ join (i.expected,b ++ "am","paśyati") := by
  constructor
  · unfold read
    obtain ⟨j,c⟩ := recover z
    simp only [List.contains_iff_mem,Option.ite_none_right_eq_some,Option.some.injEq,
      Prod.mk.injEq]
    rintro ⟨h,rfl,rfl⟩
    exact h
  · intro h
    simp only [read,inverse h,List.contains_iff_mem,h,if_true]

theorem unique {i j : Gomati.Item} {b z : String}
    (h : z ∈ join (i.expected,b ++ "am","paśyati")) (k : Surface j z) :
    b = "avatār" ∧ i = j := by
  have g : z ∈ join (j.expected,"avatār" ++ "am","paśyati") := (joined j z).mpr k
  have e := Prod.mk.inj ((inverse h).symm.trans (inverse g))
  exact ⟨e.2,e.1⟩

theorem exists_surface (i : Item) : ∃ z, Surface i z := by
  obtain ⟨z,g⟩ := (accepts i "avatār").mpr rfl
  exact ⟨z,(joined i z).mp g⟩

theorem six (i : Item) :
    (join (i.expected,"avatāram","paśyati")).Nodup ∧
    (join (i.expected,"avatāram","paśyati")).length = 6 := by
  cases i <;> decide +kernel

theorem rival (i j : Item) (z : String) (h : Surface j z) :
    z ∉ join (i.expected,"avastāram","paśyati") := by
  intro g
  exact (by decide : "avastār" ≠ "avatār") (unique (b := "avastār") (i := i) g h).1

theorem examples :
    join ("gomatī","avatāram","paśyati") =
      ["gomatyavatāraṃpaśyati","gomatyavatārampaśyati",
       "gomattyavatāraṃpaśyati","gomattyavatārampaśyati",
       "gomatiavatāraṃpaśyati","gomatiavatārampaśyati"] ∧
    read "gomattyavatārampaśyati" = some (.cow,"avatār") ∧
    read "vṛkṣavatiavastāraṃpaśyati" = some (.tree,"avastār") ∧
    read "yavamatyannampaśyati" = some (.barley,"ann") ∧
    read "gomatīavatāraṃpaśyati" = none ∧
    read "gomattiavatāraṃpaśyati" = none ∧
    read "gomatyavatāranpaśyati" = none ∧
    join ("gomatī","avatāraḥ","paśyati") = [] ∧
    join ("gomatī","avatāram","gacchati") = [] ∧
    attempt true .glide false = false ∧ attempt true .apart false = false := by
  decide +kernel

end Panini.Whole.FordContact
