import Panini.Whole.CompoundEnd
import Panini.Certified.ClusterChanges
import Panini.Grammar.Phonemes
import Panini.Batch.B197

/-!
# From a named nāsikā compound to its internal n or ṇ

The Kāśikā at 5.4.118 explicitly sends the nas replacement to 8.4.3.
The examples dru and go contrast in the resulting stem. Nyāsa's vārdhrī
has a second r after dh. We take the prescription reading of 8.4.3,
with g excluded anywhere between source and n, as in ClusterChanges.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.118.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.119.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.3.htm

Input is a formed binary node. Its first member is one vowel-final
lexeme in the unaccented B126 alphabet, unchanged from citation to
this junction. No intervening pada, homonymous prefix, independent
veto or further change of that member is assumed. The compound's
classification and naming sense are supplied. Output is the SLP1 stem
before inflection. Only the ordinary ac derivation is requested here.
CompoundEnd gives prādi its own priority, so its winners, including
the vi supplement, are outside this route. We omit alternative khura
and khara treatments, Vedic supplements and accent. Silence leaves
other derivations open. Structural tests on arbitrary phone lists
carry no lexical attestation claim.
-/

namespace Panini.Whole.NameN

open Batch Certified
open B126 (Phone Form)
open CompoundEnd (Edge Reading)
open ClusterChanges (lit)

def code (p : Phone) := Integration.Strong.slp (Grammar.Phonemes.from126 p)

structure Input where
  left : Form
  right : String := "nAsikA"
  kind : CompoundsFinal.Kind := .bahu
  named : Bool := true

def key (xs : Form) := String.mk (xs.map code)

def node (i : Input) : CompoundEnd.Input :=
  {f := {kind := i.kind, left := key i.left, right := i.right, name := i.named}}

def OpenEnd (xs : Form) := ∃ pre x, xs = pre ++ [x] ∧ x.vowel = true

def Domain (i : Input) :=
  OpenEnd i.left ∧ i.kind = .bahu ∧ i.named = true ∧ i.right = "nAsikA" ∧
  key i.left ≠ "sTUla" ∧ key i.left ∉ CompoundSuffixes.prefixes

def nasAc : Edge := ⟨"nas",some .ac,some .nas⟩
def nasa : Reading := ⟨['n','a','s'],[B008.oral .a]⟩

structure Joint where
  left : Form
  read : Reading
  deriving DecidableEq

/-! ## Recover the surviving replacement and affix together -/

def selected (i : Input) : List (Edge × Joint) :=
  let f := node i
  if i.left.getLast?.any Phone.vowel && !CompoundEnd.blocked f .name then
    (CompoundEnd.options f .name).map fun e => (e,⟨i.left,CompoundEnd.spell e⟩)
  else []

theorem open_iff (xs : Form) : xs.getLast?.any Phone.vowel = true ↔ OpenEnd xs := by
  constructor
  · intro v
    cases h : xs.getLast? with
    | none => simp [h] at v
    | some x =>
      obtain ⟨pre,k⟩ := List.getLast?_eq_some_iff.mp h
      exact ⟨pre,x,k,by simpa [h] using v⟩
  · rintro ⟨pre,x,rfl,v⟩
    simp [v]

/-- The specialized first pass is the exact projection of the previous
grammar onto its name branch, including the competing preverb test. -/
theorem replay (i : Input) (e : Edge) (j : Joint) :
    (e,j) ∈ selected i ↔ OpenEnd i.left ∧ j.left = i.left ∧
      ((.name,e,()),j.read) ∈ CompoundEnd.grammar.run (node i) := by
  simp only [selected,List.mem_ite_nil_right,Bool.and_eq_true,open_iff,
    Bool.not_eq_true',CompoundEnd.free_iff,List.mem_map,Prod.mk.injEq,
    CompoundEnd.options_iff,CompoundEnd.complete,← CompoundEnd.spell_iff]
  constructor
  · rintro ⟨⟨o,f⟩,e',a,rfl,rfl⟩
    exact ⟨o,rfl,a,f,rfl⟩
  · rcases j with ⟨x,r⟩
    rintro ⟨o,h,a,f,k⟩
    change x = i.left at h
    change CompoundEnd.spell e = r at k
    exact ⟨⟨o,f⟩,e,a,rfl,by rw [k,h]⟩

private theorem replacement (i : Input) (e : Edge) :
    CompoundEnd.Evidence (node i) .name (CompoundEnd.present (node i) e) ↔
      i.kind = .bahu ∧ i.named = true ∧ i.right = "nAsikA" ∧
      key i.left ≠ "sTUla" ∧ e = nasAc := by
  have same : CompoundTails.applyStep (node i).f (.changeAndAdd .nas .ac) =
      CompoundEnd.present (node i) nasAc := rfl
  simp only [CompoundEnd.Evidence,← CompoundTails.exactNose.iff_spec,
    CompoundTails.run,CompoundTails.proposals,same]
  simp [CompoundEnd.faithful,CompoundTails.nasalName,and_assoc]
  <;> rfl

def Prepared (i : Input) (e : Edge) (j : Joint) :=
  Domain i ∧ e = nasAc ∧ j = ⟨i.left,nasa⟩

theorem selected_iff (i : Input) (e : Edge) (j : Joint) :
    (e,j) ∈ selected i ↔ Prepared i e j := by
  have rival : CompoundEnd.Free (node i) .name ↔
      ¬ (i.kind = .bahu ∧ key i.left ∈ CompoundSuffixes.prefixes ∧
        i.right = "nAsikA") := by
    simp [← CompoundEnd.free_iff,CompoundEnd.blocked,CompoundEnd.rival,
      CompoundEnd.enabled,CompoundEnd.features,node,← Bool.not_eq_true]
  rw [replay,CompoundEnd.complete,replacement,rival,← CompoundEnd.spell_iff]
  constructor
  · rintro ⟨o,l,⟨b,n,t,k,rfl⟩,f,s⟩
    refine ⟨⟨o,b,n,t,k,fun p => f ⟨b,p,t⟩⟩,rfl,?_⟩
    rcases j with ⟨x,r⟩
    change x = i.left at l
    change nasa = r at s
    rw [l,← s]
  · rintro ⟨⟨o,b,n,t,k,p⟩,rfl,rfl⟩
    exact ⟨o,rfl,⟨b,n,t,k,rfl⟩,fun h => p h.2.1,rfl⟩

def first : Pass Input Edge Joint where
  accepts := Domain
  allows := Prepared
  run := selected
  checked := selected_iff
  progress i := by simp [Prepared]

/-! ## Search all source positions without accepting an opaque gap -/

def OpenGap (p : Phone) :=
  ClusterChanges.Pass (.plain p) ∧ p ≠ .p .g

/-- The target is the initial dental of the newly exposed member.
There are no second-member sounds between it and the first member. -/
def trial (x : Phone) (tail : Form) : ClusterChanges.Compound :=
  {w := ClusterChanges.propose (.plain x) (tail.map .plain),
   second := "nas", name := true}

def Reaches (xs : Form) :=
  ∃ pre x tail, xs = pre ++ x :: tail ∧
    ClusterChanges.Cause (.plain x) ∧ ∀ y ∈ tail, OpenGap y

theorem trial_iff (x : Phone) (tail : Form) :
    ClusterChanges.names (trial x tail) = true ↔
      ClusterChanges.Cause (.plain x) ∧ ∀ y ∈ tail, OpenGap y := by
  have emitted (xs : List ClusterChanges.Letter) :
      (xs.map ClusterChanges.Unit.segment).flatMap ClusterChanges.Unit.spell = xs := by
    induction xs <;> simp_all [ClusterChanges.Unit.spell]
  have changed : ClusterChanges.Changes (trial x tail).w := by
    unfold ClusterChanges.Changes
    simp only [trial,ClusterChanges.propose,emitted,List.cons_append,List.nil_append]
  rw [ClusterChanges.exactNames.iff_spec]
  simp only [ClusterChanges.NameSpec,changed,and_true]
  simp only [trial,ClusterChanges.propose,ClusterChanges.Path,ClusterChanges.Members,
    List.forall_mem_map]
  simp [ClusterChanges.Transparent,ClusterChanges.Unit.spell,lit,OpenGap,
    forall_and,ne_eq,eq_comm,and_assoc]

def search : Form → Bool
  | [] => false
  | x :: xs => ClusterChanges.names (trial x xs) || search xs

theorem search_iff (xs : Form) : search xs = true ↔ Reaches xs := by
  induction xs with
  | nil => simp [search,Reaches]
  | cons x xs ih =>
    rw [search,Bool.or_eq_true,trial_iff,ih]
    constructor
    · rintro (h | ⟨pre,p,tail,h,s⟩)
      · exact ⟨[],x,xs,rfl,h⟩
      · exact ⟨x::pre,p,tail,congrArg (x :: ·) h,s⟩
    · rintro ⟨_|⟨y,pre⟩,p,tail,h,s⟩
      · simp only [List.nil_append,List.cons.injEq] at h
        exact .inl (h.1.symm ▸ h.2.symm ▸ s)
      · exact .inr ⟨pre,p,tail,(List.cons.inj h).2,s⟩

private theorem gate (x : Phone) :
    B197.transparent true (code x) = true ↔ OpenGap x := by
  rw [OpenGap,← ClusterChanges.through_iff]
  cases x with
  | p sym => cases sym <;> decide
  | _ => decide

private theorem cause (x : Phone) :
    B197.trigger (code x) = true ↔ ClusterChanges.Cause (.plain x) := by
  unfold ClusterChanges.Cause
  cases x with
  | p sym => cases sym <;> decide
  | _ => decide

/-- The potentially quadratic enumeration of certified spans can be
replaced by a single nearest-first traversal, using the g-sensitive
mode even when g occurs strictly inside the first member. -/
-- connects: Panini.Certified.ClusterChanges | Panini.Batch.B197 | fast | Compare every proposed compound span with one reverse scan of the entire SLP1 member.
theorem fast (xs : Form) : search xs = B197.scan true (xs.reverse.map code) := by
  rw [Bool.eq_iff_iff,search_iff,B197.scan_iff]
  constructor
  · rintro ⟨pre,x,tail,rfl,c,g⟩
    refine ⟨tail.reverse.map code,code x,pre.reverse.map code,?_,?_,(cause x).mpr c⟩
    · simp
    · simpa [List.all_eq_true,gate] using g
  · rintro ⟨gap,c,more,h,g,t⟩
    obtain ⟨ys,zs,r,eq,k⟩ := List.map_eq_append_iff.mp h
    obtain ⟨x,pre,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp k
    subst gap
    refine ⟨pre.reverse,x,ys.reverse,?_,(cause x).mp t,?_⟩
    · simpa using congrArg List.reverse r
    · simpa [List.all_eq_true,gate] using g

/-- No earlier trigger can cross g or an ordinary opaque non-trigger.
All later triggers are still examined. -/
theorem reset (pre tail : Form) (b : Phone) (bar : ¬ OpenGap b)
    (quiet : ¬ ClusterChanges.Cause (.plain b)) :
    search (pre ++ b :: tail) = search tail := by
  induction pre with
  | nil =>
    have h : ClusterChanges.names (trial b tail) = false :=
      Bool.eq_false_iff.mpr (fun t => quiet ((trial_iff _ _).mp t).1)
    simp [search,h]
  | cons x pre ih =>
    have h : ClusterChanges.names (trial x (pre ++ b :: tail)) = false :=
      Bool.eq_false_iff.mpr (fun t => bar (((trial_iff _ _).mp t).2 b (by simp)))
    simp only [List.cons_append,search,h,Bool.false_or,ih]

/-! ## Realize the actual reading -/

def Ready (j : Joint) :=
  j.read.body.head? = some 'n' ∧ j.read.ending = [B008.oral .a]

def Choose (xs : Form) (z : Char) :=
  (Reaches xs ∧ z = 'R') ∨ (¬ Reaches xs ∧ z = 'n')

def onset (xs : Form) := if B197.scan true (xs.reverse.map code) then 'R' else 'n'

theorem onset_iff (xs : Form) (z : Char) : onset xs = z ↔ Choose xs z := by
  rw [onset,← fast]
  by_cases h : Reaches xs
  · rw [if_pos ((search_iff xs).mpr h)]
    simp [Choose,h,eq_comm]
  · rw [if_neg (fun k => h ((search_iff xs).mp k))]
    simp [Choose,h,eq_comm]

def finish (j : Joint) : List (Char × String) :=
  if j.read.body.head? == some 'n' && j.read.ending == [B008.oral .a] then
    let z := onset j.left
    [(z,String.mk (j.left.map code ++ z :: j.read.body.tail ++ j.read.ending.map fun _ => 'a'))]
  else []

def Spelled (j : Joint) (z : Char) (w : String) :=
  Ready j ∧ Choose j.left z ∧
  w = String.mk (j.left.map code ++ z :: j.read.body.tail ++ ['a'])

theorem finish_iff (j : Joint) (z : Char) (w : String) :
    (z,w) ∈ finish j ↔ Spelled j z w := by
  simp only [finish,List.mem_ite_nil_right,Bool.and_eq_true,beq_iff_eq,
    List.mem_singleton,Prod.mk.injEq,Spelled,Ready,← onset_iff]
  constructor
  · rintro ⟨⟨n,e⟩,rfl,rfl⟩
    exact ⟨⟨n,e⟩,rfl,by rw [e]; rfl⟩
  · rintro ⟨⟨n,e⟩,rfl,rfl⟩
    exact ⟨⟨n,e⟩,rfl,by rw [e]; rfl⟩

def last : Pass Joint Char String where
  accepts := Ready
  allows := Spelled
  run := finish
  checked := finish_iff
  progress j := by simp [Spelled,← onset_iff]

theorem feeds : first.Feeds last := by
  rintro i e j h
  obtain ⟨_,_,rfl⟩ := (show Prepared i e j from h)
  exact ⟨rfl,rfl⟩

def grammar := first.chain last feeds

def stem (xs : Form) (z : Char) := String.mk (xs.map code ++ [z,'a','s','a'])

-- connects: Panini.Whole.CompoundEnd | Panini.Certified.ClusterChanges | exact_run | The winning nas plus ac reading supplies the nonfinal dental. A source in the very same first member must reach it without crossing g.
theorem exact_run (i : Input) (e : Edge) (j : Joint) (z : Char) (w : String) :
    ((e,j,z),w) ∈ grammar.run i ↔
      Domain i ∧ e = nasAc ∧ j = ⟨i.left,nasa⟩ ∧ Choose i.left z ∧ w = stem i.left z := by
  rw [grammar.checked]
  change Prepared i e j ∧ Spelled j z w ↔ _
  constructor
  · rintro ⟨⟨d,rfl,rfl⟩,_,c,h⟩
    exact ⟨d,rfl,rfl,c,by simpa [nasa,stem] using h⟩
  · rintro ⟨d,rfl,rfl,c,h⟩
    exact ⟨⟨d,rfl,rfl⟩,⟨rfl,rfl⟩,c,by simpa [nasa,stem] using h⟩

theorem surface_iff (i : Input) (w : String) :
    w ∈ grammar.outputs i ↔ Domain i ∧
      ((Reaches i.left ∧ w = stem i.left 'R') ∨
       (¬ Reaches i.left ∧ w = stem i.left 'n')) := by
  simp only [Pass.outputs,List.mem_map,Prod.exists,exact_run]
  constructor
  · rintro ⟨e,j,z,_,⟨d,_,_,c,h⟩,rfl⟩
    rcases c with ⟨r,rfl⟩ | ⟨r,rfl⟩
    · exact ⟨d,.inl ⟨r,h⟩⟩
    · exact ⟨d,.inr ⟨r,h⟩⟩
  · rintro ⟨d,⟨r,h⟩ | ⟨r,h⟩⟩
    · exact ⟨_,_,'R',w,⟨d,rfl,rfl,.inl ⟨r,rfl⟩,h⟩,rfl⟩
    · exact ⟨_,_,'n',w,⟨d,rfl,rfl,.inr ⟨r,rfl⟩,h⟩,rfl⟩

theorem progress (i : Input) : Domain i ↔
    ((nasAc,⟨i.left,nasa⟩,onset i.left),stem i.left (onset i.left)) ∈ grammar.run i := by
  simp [exact_run,← onset_iff]

/-! Only the single obligatory edge is inspected after the rival test.
Each admitted edge has one continuation. The executable scan consumes
one phone per recursive step, at most the length of the first member.
The comparison search also decreases on the tail and checks finite spans. -/
theorem bounded (i : Input) : (grammar.run i).length ≤ 1 := by
  have h : (selected i).length ≤ 1 := by
    simp only [selected,CompoundEnd.options,CompoundEnd.optional]
    split <;> simp
    split <;> simp
  have f (j : Joint) : (finish j).length ≤ 1 := by
    rw [finish]
    split <;> simp
  change ((selected i).flatMap fun p =>
    (finish p.2).map fun q => ((p.1,p.2,q.1),q.2)).length ≤ 1
  cases k : selected i with
  | nil => simp
  | cons p ps =>
    rw [k,List.length_cons] at h
    have empty : ps = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [empty] using f p.2

def dru : Input := {left := [.p .d,.p .r,.p .u]}
def go : Input := {left := [.p .g,.p .o]}
def vardhri : Input := {left := [.p .v,.aa,.p .r,.p .dh,.p .r,.ii]}

theorem examples :
    grammar.run dru = [((nasAc,⟨dru.left,nasa⟩,'R'),"druRasa")] ∧
    grammar.outputs go = ["gonasa"] ∧ grammar.outputs vardhri = ["vArDrIRasa"] := by
  decide

/-- Structural controls. The first two distinguish g from another
velar in the same position. Dental t blocks even on the ordinary path.
A new r after g starts a fresh span. -/
theorem internal_controls :
    grammar.outputs {left := [.p .m,.p .«ṛ»,.p .g,.p .a]} = ["mfganasa"] ∧
    grammar.outputs {left := [.p .m,.p .«ṛ»,.p .k,.p .a]} = ["mfkaRasa"] ∧
    grammar.outputs {left := [.p .m,.p .«ṛ»,.p .t,.p .a]} = ["mftanasa"] ∧
    grammar.outputs {left := [.p .m,.p .«ṛ»,.p .g,.p .r,.p .a]} = ["mfgraRasa"] := by
  decide

theorem exclusions :
    grammar.outputs {dru with named := false} = [] ∧
    grammar.outputs {dru with kind := .tat} = [] ∧
    grammar.outputs {dru with right := "nas"} = [] ∧
    grammar.outputs {left := [.p .s,.p .th,.uu,.p .l,.p .a]} = [] ∧
    grammar.outputs {left := [.p .p,.p .r,.p .a]} = [] ∧
    grammar.outputs {left := [.p .d,.p .r]} = [] := by
  decide

end Panini.Whole.NameN
