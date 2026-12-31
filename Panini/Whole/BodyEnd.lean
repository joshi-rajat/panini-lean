import Panini.Certified.CompoundTails
import Panini.Certified.Sandhi
import Panini.Certified.LexicalChanges
import Panini.Whole.Pass

/-!
# The internal contact created by a compound-final replacement, 5.4.131–134

An already analyzed compound has SLP1 member keys. Feminine refers to
the external referent and name to the whole compound. We retain all
earlier keys verbatim. Only the final constituent is realized as phones.

Kāśikā and Nyāsa on these four rules explain the feminine restriction,
the two different contacts left by anaṅ, the additional unchanged name
in dhanus and y-loss after niṅ in jāyā. References by wording follow
the numbering in the local modules even where a commentary's link differs.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.131.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.132.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.133.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.134.htm

The fragment ends at ūdhan, dhanvan, retained dhanus or jāni. It covers
the new internal junction only. Inter-member sandhi, prior changes of the
first member, accent, feminine extensions and declension are outside it.
It does not decide whether to form the compound. Other samāsāntas
(5.4.121–130, 135–140) are outside this family.
-/

namespace Panini.Whole.BodyEnd

open Certified
open CompoundsFinal (Frame Piece)
open CompoundTails (Substitute Query replace Replaced Realizes Unchanged)
open Batch.B126 (Phone Form beforeVowel)

structure Input where
  f : Frame
  feminine : Bool := false

abbrev Mark := Option Substitute
abbrev Pending := List String × String
abbrev Result := List String × Form

def prior (x : Input) := x.f.earlier ++ [x.f.left]

def pending (x : Input) (t : Mark) : Pending :=
  (prior x, match t with
    | some m => replace x.f.right m
    | none => x.f.right)

/-- Check the entire constituent, including the proposed later input. -/
def probe (x : Input) (t : Mark) : Query :=
  let p := pending x t
  ⟨x.f,(⟨x.f.kind,(p.1 ++ [p.2]).map Piece.member⟩,t),{feminine := x.feminine}⟩

def udder (x : Input) :=
  CompoundTails.run .bahu (.change .anang) false
    (CompoundTails.ending "UDas" (fun _ a => a.feminine)) (probe x (some .anang))

def bow (x : Input) := CompoundTails.bow (probe x (some .anang))
def retained (x : Input) := CompoundTails.namedBow (probe x none)

def wife (x : Input) :=
  CompoundTails.run .bahu (.change .ning) false
    (CompoundTails.ending "jAyA" (fun _ _ => true)) (probe x (some .ning))

def Udder (x : Input) := x.f.kind = .bahu ∧ x.f.right = "UDas" ∧ x.feminine = true
def Bow (x : Input) := x.f.kind = .bahu ∧ x.f.right = "Danus"
def Wife (x : Input) := x.f.kind = .bahu ∧ x.f.right = "jAyA"

theorem udder_iff (x : Input) : udder x ↔ Udder x := by
  rw [udder,CompoundTails.exactUdder.iff_spec]
  by_cases h : x.f.right = "UDas" <;>
    simp [CompoundTails.udderSpec,Udder,Replaced,Realizes,probe,pending,prior,h,
      List.map_reverse,show replace "UDas" .anang = "UDaan" by decide]

theorem bow_iff (x : Input) : bow x ↔ Bow x := by
  rw [bow,CompoundTails.exactBow.iff_spec]
  by_cases h : x.f.right = "Danus" <;>
    simp [CompoundTails.bowSpec,Bow,Replaced,Realizes,probe,pending,prior,h,
      List.map_reverse,show replace "Danus" .anang = "Danuan" by decide]

theorem retained_iff (x : Input) : retained x ↔ Bow x ∧ x.f.name = true := by
  rw [retained,CompoundTails.exactNamedBow.iff_spec]
  simp [CompoundTails.namedBowSpec,Bow,Replaced,Unchanged,Realizes,probe,pending,
    prior,List.map_reverse,and_assoc]

theorem wife_iff (x : Input) : wife x ↔ Wife x := by
  rw [wife,CompoundTails.exactWife.iff_spec]
  by_cases h : x.f.right = "jAyA" <;>
    simp [CompoundTails.wifeSpec,Wife,Replaced,Realizes,probe,pending,prior,h,
      List.map_reverse,show replace "jAyA" .ning = "jAyni" by decide]

/-- The unchanged choice is licensed only as an alternative to the
regular bow treatment. The regular edited path occurs just once. -/
def issue (x : Input) : List (Mark × Pending) :=
  (if udder x then [(some .anang,pending x (some .anang))] else []) ++
  (if bow x then [(some .anang,pending x (some .anang))] else []) ++
  (if retained x then [(none,pending x none)] else []) ++
  (if wife x then [(some .ning,pending x (some .ning))] else [])

def Origin (x : Input) (t : Mark) (p : Pending) :=
  ((Udder x ∧ (t,p) = (some .anang,prior x,"UDaan")) ∨
   (Bow x ∧ (t,p) = (some .anang,prior x,"Danuan"))) ∨
    (Bow x ∧ x.f.name = true) ∧ (t,p) = (none,prior x,"Danus") ∨
    Wife x ∧ (t,p) = (some .ning,prior x,"jAyni")

theorem issue_iff (x : Input) (t : Mark) (p : Pending) :
    (t,p) ∈ issue x ↔ Origin x t p := by
  simp only [issue,List.mem_append,List.mem_ite_nil_right,List.mem_singleton,
    udder_iff,bow_iff,retained_iff,wife_iff,Origin,or_assoc]
  refine or_congr (and_congr_right fun h => ?_)
    (or_congr (and_congr_right fun h => ?_)
      (or_congr (and_congr_right fun h => ?_) (and_congr_right fun h => ?_)))
  · simp only [pending,h.2.1,show replace "UDas" .anang = "UDaan" by decide]
  · simp only [pending,h.2,show replace "Danus" .anang = "Danuan" by decide]
  · simp only [pending,h.1.2]
  · simp only [pending,h.2,show replace "jAyA" .ning = "jAyni" by decide]

def Domain (x : Input) := Udder x ∨ Bow x ∨ Wife x

def selection : Pass Input Mark Pending where
  accepts := Domain
  allows := Origin
  run := issue
  checked := issue_iff
  progress x := by
    constructor
    · rintro (u | b | w)
      · exact ⟨_,_,.inl (.inl ⟨u,rfl⟩)⟩
      · exact ⟨_,_,.inl (.inr ⟨b,rfl⟩)⟩
      · exact ⟨_,_,.inr (.inr ⟨w,rfl⟩)⟩
    · rintro ⟨_,_,(⟨u,_⟩ | ⟨b,_⟩) | ⟨⟨b,_⟩,_⟩ | ⟨w,_⟩⟩
      · exact .inl u
      · exact .inr (.inl b)
      · exact .inr (.inl b)
      · exact .inr (.inr w)

/- The two replacement sounds occupy the final two places. Read the
immediately preceding sound, too. Unknown characters fail decoding. -/
def slp : Char → Option Phone
  | 'a' => some (.p .a)
  | 'A' => some .aa
  | 'i' => some (.p .i)
  | 'u' => some (.p .u)
  | 'U' => some .uu
  | 'n' => some (.p .n)
  | 's' => some (.p .s)
  | 'D' => some (.p .dh)
  | 'j' => some (.p .j)
  | 'y' => some (.p .y)
  | _ => none

@[ext] structure Cut where
  left : Form
  a : Phone
  b : Phone
  z : Phone
  deriving DecidableEq, Repr

def separate : Form → Option Cut
  | z :: b :: a :: rest => some ⟨rest.reverse,a,b,z⟩
  | _ => none

def parse (w : String) := (w.toList.mapM slp).bind fun ps => separate ps.reverse

def Spells (w : String) (c : Cut) :=
  w.toList.mapM slp = some (c.left ++ [c.a,c.b,c.z])

private theorem separate_iff (r : Form) (c : Cut) :
    separate r = some c ↔ r = c.z :: c.b :: c.a :: c.left.reverse := by
  rcases r with _ | ⟨z,_ | ⟨b,_ | ⟨a,rest⟩⟩⟩ <;>
    simp [separate,Cut.ext_iff,List.reverse_eq_iff,and_comm,and_left_comm,and_assoc]

theorem parse_iff (w : String) (c : Cut) : parse w = some c ↔ Spells w c := by
  unfold parse Spells
  cases w.toList.mapM slp with
  | none => simp
  | some ps =>
    rw [Option.some.injEq]
    change separate ps.reverse = some c ↔ ps = c.left ++ [c.a,c.b,c.z]
    rw [separate_iff,List.reverse_eq_iff]
    simp

inductive Action where
  | contract | glide | erase | stay
  deriving DecidableEq, Repr

def joined (c : Cut) (o : Form) : Sandhi.Window :=
  ⟨.ordinary c.a,.ordinary c.b,true,o.map Sandhi.Letter.ordinary⟩

def vowel (c : Cut) : Sandhi.Context :=
  {w := joined c [c.b],tail := [.ordinary c.z]}

def turn (c : Cut) : Sandhi.Window := joined c (beforeVowel c.a ++ [c.b])

def loss (c : Cut) : LexicalChanges.Loss :=
  ⟨c.left,c.a,[c.b,c.z],.internal,c.left ++ [c.b,c.z]⟩

/-- No original lexical key or proposed rule is available at this point.
The unchanged name branch has n,u,s at the right edge, with no new
operation. These tests concern the single internal contact in this family. -/
def repair (c : Cut) : Action × Form :=
  if Sandhi.internal (vowel c) then (.contract,c.left ++ [c.b,c.z])
  else if Sandhi.beforeVowel Sandhi.yan (turn c) then
    (.glide,c.left ++ beforeVowel c.a ++ [c.b,c.z])
  else if LexicalChanges.loseGlide (loss c) then (.erase,c.left ++ [c.b,c.z])
  else (.stay,c.left ++ [c.a,c.b,c.z])

def Contact (c : Cut) (t : Action) (o : Form) :=
  let m := Sandhi.Internal (vowel c)
  let g := Sandhi.BeforeVowel Sandhi.yanRows (turn c)
  let d := LexicalChanges.LostGlide (loss c)
  (m ∧ t = .contract ∧ o = c.left ++ [c.b,c.z]) ∨
  (¬m ∧ g ∧ t = .glide ∧ o = c.left ++ beforeVowel c.a ++ [c.b,c.z]) ∨
  (¬m ∧ ¬g ∧ d ∧ t = .erase ∧ o = c.left ++ [c.b,c.z]) ∨
  (¬m ∧ ¬g ∧ ¬d ∧ t = .stay ∧ o = c.left ++ [c.a,c.b,c.z])

theorem repair_iff (c : Cut) (t : Action) (o : Form) :
    (t,o) = repair c ↔ Contact c t o := by
  by_cases m : Sandhi.Internal (vowel c)
  · simp [repair,Contact,Sandhi.exactInternal.iff_spec,m]
  by_cases g : Sandhi.BeforeVowel Sandhi.yanRows (turn c)
  · simp [repair,Contact,Sandhi.exactInternal.iff_spec,Sandhi.exactGlide.iff_spec,m,g]
  by_cases d : LexicalChanges.LostGlide (loss c) <;>
    simp [repair,Contact,Sandhi.exactInternal.iff_spec,Sandhi.exactGlide.iff_spec,
      LexicalChanges.exactGlide.iff_spec,m,g,d]

def changes (w : String) : List (Action × Form) := (parse w).toList.map repair

def finish (p : Pending) : List (Action × Result) :=
  (changes p.2).map fun (t,ps) => (t,p.1,ps)

def Realization (p : Pending) (t : Action) (o : Result) :=
  o.1 = p.1 ∧ ∃ c, Spells p.2 c ∧ Contact c t o.2

theorem finish_iff (p : Pending) (t : Action) (o : Result) :
    (t,o) ∈ finish p ↔ Realization p t o := by
  obtain ⟨l,r⟩ := o
  simp only [finish,changes,List.mem_map,Option.mem_toList,Option.mem_def,parse_iff,Realization]
  constructor
  · rintro ⟨_,⟨c,h,rfl⟩,e⟩
    obtain ⟨e₁,e₂,e₃⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    exact ⟨e₂.symm,c,h,(repair_iff _ _ _).mp (Prod.ext e₁.symm e₃.symm)⟩
  · rintro ⟨rfl,c,h,hc⟩
    exact ⟨(t,r),⟨c,h,(repair_iff _ _ _).mpr hc |>.symm⟩,rfl⟩

def phonology : Pass Pending Action Result where
  accepts p := ∃ c, Spells p.2 c
  allows := Realization
  run := finish
  checked := finish_iff
  progress p := by
    constructor
    · rintro ⟨c,h⟩
      exact ⟨(repair c).1,(p.1,(repair c).2),rfl,c,h,(repair_iff _ _ _).mp rfl⟩
    · rintro ⟨_,_,_,c,h,_⟩
      exact ⟨c,h⟩

theorem feeds : selection.Feeds phonology := by
  intro x t p h
  change Origin x t p at h
  change ∃ c, Spells p.2 c
  rcases h with (⟨_,e⟩ | ⟨_,e⟩) | ⟨_,e⟩ | ⟨_,e⟩ <;>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  · exact ⟨⟨[.uu,.p .dh],.p .a,.p .a,.p .n⟩,rfl⟩
  · exact ⟨⟨[.p .dh,.p .a,.p .n],.p .u,.p .a,.p .n⟩,rfl⟩
  · exact ⟨⟨[.p .dh,.p .a],.p .n,.p .u,.p .s⟩,rfl⟩
  · exact ⟨⟨[.p .j,.aa],.p .y,.p .n,.p .i⟩,rfl⟩

def grammar := selection.chain phonology feeds

-- connects: Panini.Certified.CompoundTails | Panini.Certified.Sandhi | replay | Use the actual edited member to select the internal a contraction or u to v change, allowing retained dhanus only on the naming branch.
-- connects: Panini.Certified.CompoundTails | Panini.Certified.LexicalChanges | replay | Match every member and the intermediate niṅ substitution before checking the y and n adjacency licensing y-loss.
theorem replay (x : Input) (m : Mark) (p : Pending) (t : Action) (o : Result) :
    ((m,p,t),o) ∈ grammar.run x ↔ Origin x m p ∧ Realization p t o :=
  grammar.checked x (m,p,t) o

theorem progress (x : Input) : Domain x ↔ grammar.run x ≠ [] := grammar.productive x


/- These are statements about the final spelling, independent of histories. -/
def udhan : Form := [.uu,.p .dh,.p .a,.p .n]
def dhanvan : Form := [.p .dh,.p .a,.p .n,.p .v,.p .a,.p .n]
def dhanus : Form := [.p .dh,.p .a,.p .n,.p .u,.p .s]
def jani : Form := [.p .j,.aa,.p .n,.p .i]

def Reading (x : Input) (o : Result) :=
  (Udder x ∧ o = (prior x,udhan)) ∨
  (Bow x ∧ o = (prior x,dhanvan)) ∨
  ((Bow x ∧ x.f.name = true) ∧ o = (prior x,dhanus)) ∨
  (Wife x ∧ o = (prior x,jani))

private theorem glue {a b c d : List Result} (e : a = b) (f : c = d) :
    a ++ c = b ++ d := by rw [e,f]

theorem listing (x : Input) : grammar.outputs x =
    (if udder x then [(prior x,udhan)] else []) ++
    (if bow x then [(prior x,dhanvan)] else []) ++
    (if retained x then [(prior x,dhanus)] else []) ++
    (if wife x then [(prior x,jani)] else []) := by
  rw [grammar,Pass.outputs_chain]
  change (((issue x).map Prod.snd).flatMap phonology.outputs) = _
  simp only [issue,List.map_append,List.flatMap_append]
  refine glue (glue (glue ?_ ?_) ?_) ?_
  · split
    · next h =>
      simp [pending,((udder_iff x).mp h).2.1,Pass.outputs,phonology,finish,
        show replace "UDas" .anang = "UDaan" by decide,
        show changes "UDaan" = [(.contract,udhan)] by decide]
    · rfl
  · split
    · next h =>
      simp [pending,((bow_iff x).mp h).2,Pass.outputs,phonology,finish,
        show replace "Danus" .anang = "Danuan" by decide,
        show changes "Danuan" = [(.glide,dhanvan)] by decide]
    · rfl
  · split
    · next h =>
      simp [pending,((retained_iff x).mp h).1.2,Pass.outputs,phonology,finish,
        show changes "Danus" = [(.stay,dhanus)] by decide]
    · rfl
  · split
    · next h =>
      simp [pending,((wife_iff x).mp h).2,Pass.outputs,phonology,finish,
        show replace "jAyA" .ning = "jAyni" by decide,
        show changes "jAyni" = [(.erase,jani)] by decide]
    · rfl

theorem results (x : Input) (o : Result) :
    o ∈ grammar.outputs x ↔ Reading x o := by
  simp only [listing,List.mem_append,List.mem_ite_nil_right,List.mem_singleton,
    Reading,udder_iff,bow_iff,retained_iff,wife_iff,or_assoc]

/-- Selection tests four finite alternatives. Each resulting key is
scanned once by mapM and split by reversal. One repair is made per
successful split. There is no subsequent contact loop. -/
theorem bound (x : Input) :
    (grammar.run x).length ≤ 2 ∧
    ((grammar.run x).length = 2 ↔ Bow x ∧ x.f.name = true) := by
  have l : (grammar.outputs x).length = (grammar.run x).length := by simp [Pass.outputs]
  rw [← l,listing]
  by_cases b : Bow x
  · have u : ¬ Udder x := by simp [Udder,b.2]
    have w : ¬ Wife x := by simp [Wife,b.2]
    cases e : x.f.name <;> simp [udder_iff,bow_iff,wife_iff,retained_iff,b,u,w,e]
  · by_cases u : Udder x
    · have w : ¬ Wife x := by simp [Wife,u.2.1]
      simp [udder_iff,bow_iff,wife_iff,retained_iff,b,u,w]
    · by_cases w : Wife x <;> simp [udder_iff,bow_iff,wife_iff,retained_iff,b,u,w]

private def named : Input :=
  {f := {kind := .bahu,left := "Sata",right := "Danus",numeral := true,name := true}}
private def ordinary : Input := {named with f.name := false}
private def pot : Input :=
  {f := {kind := .bahu,left := "kuRqa",right := "UDas"},feminine := true}
private def aged : Input :=
  {f := {kind := .bahu,left := "vfdDa",right := "jAyA"}}

example : grammar.run named =
    [((some .anang,(["Sata"],"Danuan"),.glide),(["Sata"],dhanvan)),
     ((none,(["Sata"],"Danus"),.stay),(["Sata"],dhanus))] := by decide

example : grammar.outputs ordinary = [(["Sata"],dhanvan)] := by decide
example : (["Sata"],dhanus) ∉ grammar.outputs ordinary := by decide
example : ((none,(["Sata"],"Danus"),.glide),(["Sata"],dhanvan)) ∉
    grammar.run named := by decide

example : grammar.run pot =
    [((some .anang,(["kuRqa"],"UDaan"),.contract),(["kuRqa"],udhan))] := by decide
example : grammar.outputs {pot with feminine := false} = [] := by decide
example : grammar.outputs {pot with f.kind := .tat} = [] := by decide

example : grammar.run aged =
    [((some .ning,(["vfdDa"],"jAyni"),.erase),(["vfdDa"],jani))] := by decide
example : ((some .ning,(["vfdDa"],"jAni"),.erase),(["vfdDa"],jani)) ∉
    grammar.run aged := by decide
example : grammar.outputs {aged with f.name := true} = [(["vfdDa"],jani)] := by decide
example : grammar.outputs {aged with f.right := "jAni"} = [] := by decide

end Panini.Whole.BodyEnd
