import Panini.Certified.Feminines
import Panini.Certified.FeminineDerivations
import Panini.Whole.Pass

/-!
# 4.1.5, 7–13 at the feminine stem boundary

This pass takes an analyzed Stem. It enters through an actual ṛ/n grant
or through pād with a prior compound-final deletion. It records the pending
body and marked ṅīp before the vetoes. On the pād route this is the anchor
of the two alternatives, so replacing both by ṭāp has just one history.
Bare means that the input body passes on without a feminine suffix.
An empty list means that neither entry condition held.

The Kāśikā on 4.1.7 treats r as coupled to the otherwise available ṅīp.
The Nyāsa on 4.1.13 restores this *pair* in the bahuvrīhi alternative.
A lexical prohibition under 4.1.10 suppresses all overt feminine endings.
For pād the ṛc is the referent, independently of register.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.10.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.13.htm

Scope is the primary prescriptions, before the separate haś restriction
(e.g. sahayudhvan), 4.1.28, special obligatory formations such as 5.4.139,
ḍit deletion, 6.4.130, inflection and phonology. Inputs supply suffix and
compound history, ṣaṭ designation and lexical keys. The pass only settles
these proposals, independently of 4.1.4, 4.1.6 and other sources.
-/

namespace Panini.Whole.VanStem
open Certified
open Feminines (Stem Offer Feminine Ends Svasradi Reduced PossessiveAn)
open FeminineDerivations.Early (History Coupled vanSpec van exactVan
  options choices optionSpec exactOptions)

abbrev Form := List Char × Offer

inductive Origin where
  | rn | pad
  deriving DecidableEq, Repr

abbrev Pending := Origin × Form

def original (s : Stem) (o : Offer) : Form := (s.word.toList, o)
def shifted (s : Stem) : Form := (s.word.toList.dropLast ++ ['r'], .ngip)
def test (r : Feminines.Choices) (s : Stem) (a : Offer) :=
  Feminines.run r ⟨s,s.word,a⟩

/- Independent evidence for the domains and the competing prohibitions. -/
def RN (s : Stem) := Feminine s ∧ (Ends s 'ṛ' ∨ Ends s 'n')
def Van (s : Stem) := Feminine s ∧ History s ∧ ∃ p, s.word.toList = p ++ ['v','a','n']
def Ban (s : Stem) := Feminine s ∧ (s.sat = true ∨ Svasradi s)
def Block (s : Stem) := Feminine s ∧
  ((∃ p, p ++ ['m','a','n'] = s.word.toList) ∨ PossessiveAn s)

def veto (s : Stem) :=
  test Feminines.manBlock s .vetoNgip || test Feminines.anBlock s .vetoNgip

theorem rn_iff (s : Stem) : test Feminines.rn s .ngip ↔ RN s := by
  rw [test, Feminines.exactRN.iff_spec]
  simp [Feminines.rnSpec, Feminines.Puts, RN]

theorem pad_iff (s : Stem) : test Feminines.pad s .ngip ↔ Reduced s := by
  rw [test, Feminines.exactPad.iff_spec]
  simp [Feminines.padSpec, Feminines.Puts]

theorem verse_iff (s : Stem) : test Feminines.verse s .tap ↔ Reduced s ∧ s.rc = true := by
  rw [test, Feminines.exactVerse.iff_spec]
  simp [Feminines.verseSpec, Feminines.Puts]

theorem ban_iff (s : Stem) : test Feminines.suppress s .vetoAll ↔ Ban s := by
  rw [test, Feminines.exactSuppression.iff_spec]
  simp [Feminines.suppressionSpec, Feminines.Puts, Ban]

theorem block_iff (s : Stem) : veto s ↔ Block s := by
  rw [veto, Bool.or_eq_true, test, test,
    Feminines.exactMan.iff_spec, Feminines.exactAn.iff_spec]
  simp [Feminines.manSpec, Feminines.anSpec, Feminines.Puts, Block, and_or_left]

theorem paired_iff (s : Stem) (f : Form) :
    vanSpec ⟨s,f⟩ ↔ Van s ∧ f = shifted s := by
  constructor
  · rintro ⟨hf,his,p,hp,e⟩
    refine ⟨⟨hf,his,p,hp⟩,?_⟩
    change s.word.toList = p ++ ['v','a','n'] at hp
    change f = (p ++ ['v','a','r'], Offer.ngip) at e
    unfold shifted
    rw [hp,e]
    simp [List.dropLast_append_of_ne_nil]
  · rintro ⟨⟨hf,his,p,hp⟩,rfl⟩
    refine ⟨hf,his,p,hp,?_⟩
    change shifted s = (p ++ ['v','a','r'], Offer.ngip)
    unfold shifted
    rw [hp]
    simp [List.dropLast_append_of_ne_nil]

def primary (s : Stem) : Form :=
  if van ⟨s,shifted s⟩ then shifted s else original s .ngip

def Primary (s : Stem) (f : Form) :=
  vanSpec ⟨s,f⟩ ∨ (¬Van s ∧ f = original s .ngip)

theorem primary_iff (s : Stem) (f : Form) : f = primary s ↔ Primary s f := by
  by_cases h : Van s <;> simp [primary,Primary,exactVan.iff_spec,paired_iff,h]

def issue (s : Stem) : List Pending :=
  (if test Feminines.rn s .ngip then [(.rn,primary s)] else []) ++
  (if test Feminines.pad s .ngip then [(.pad,original s .ngip)] else [])

def Anchor (s : Stem) (p : Pending) : Prop :=
  match p.1 with
  | .rn => RN s ∧ Primary s p.2
  | .pad => Reduced s ∧ p.2 = original s .ngip

theorem issue_iff (s : Stem) (p : Pending) : p ∈ issue s ↔ Anchor s p := by
  obtain ⟨k,f⟩ := p
  cases k <;> simp [issue,List.mem_ite_nil_right,rn_iff,pad_iff,Anchor,primary_iff]

/-- 4.1.13 can reintroduce ṅīp only by matching the whole earlier result.
A fresh ḍāp or bare path starts from the original body. -/
def alternatives (s : Stem) (prior : Form) : List Form :=
  (choices s).filter fun f => f.2 != .ngip || f == prior

def Substitute (s : Stem) (prior f : Form) :=
  f = original s .dap ∨ f = original s .bare ∨
    (s.kind = .bahuvrihi ∧ Coupled ⟨s,f⟩ ∧ f = prior)

theorem alternatives_iff (s : Stem) (prior f : Form) (blocked : Block s) :
    f ∈ alternatives s prior ↔ Substitute s prior f := by
  have chosen : f ∈ choices s ↔ optionSpec ⟨s,f⟩ := by
    simpa only [options,List.contains_iff] using exactOptions.iff_spec ⟨s,f⟩
  have coupledAffix (c : Coupled ⟨s,f⟩) : f.2 = .ngip := by
    obtain ⟨_,p,_,e⟩ := c
    exact congrArg Prod.snd e
  rw [alternatives,List.mem_filter,chosen,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  change (Feminine s ∧ _ ∧ (f = original s .dap ∨ f = original s .bare ∨
    s.kind = .bahuvrihi ∧ Coupled ⟨s,f⟩)) ∧ (f.2 ≠ .ngip ∨ f = prior) ↔ _
  constructor
  · rintro ⟨⟨_,_,hd | hb | ⟨k,c⟩⟩,pass⟩
    · exact .inl hd
    · exact .inr (.inl hb)
    · exact .inr (.inr ⟨k,c,pass.resolve_left (fun n => n (coupledAffix c))⟩)
  · rintro (hd | hb | ⟨k,c,e⟩)
    · exact ⟨⟨blocked.1,blocked.2,.inl hd⟩,.inl (by rw [hd]; simp [original])⟩
    · exact ⟨⟨blocked.1,blocked.2,.inr (.inl hb)⟩,.inl (by rw [hb]; simp [original])⟩
    · exact ⟨⟨blocked.1,blocked.2,.inr (.inr ⟨k,c⟩)⟩,.inr e⟩

def release (s : Stem) (p : Pending) : List Form :=
  if test Feminines.suppress s .vetoAll then [original s .bare]
  else match p.1 with
    | .rn => if veto s then alternatives s p.2 else [p.2]
    | .pad => if test Feminines.verse s .tap then [original s .tap]
              else (Feminines.pad s).map (original s)

def Foot (s : Stem) (f : Form) :=
  (s.rc = true ∧ f = original s .tap) ∨
  (s.rc = false ∧ (f = original s .ngip ∨ f = original s .bare))

def Settlement (s : Stem) (p : Pending) (f : Form) :=
  (Ban s ∧ f = original s .bare) ∨
  (¬Ban s ∧ match p.1 with
    | .rn => (Block s ∧ Substitute s p.2 f) ∨ (¬Block s ∧ f = p.2)
    | .pad => Foot s f)

theorem release_iff (s : Stem) (p : Pending) (f : Form) (h : Anchor s p) :
    f ∈ release s p ↔ Settlement s p f := by
  by_cases b : Ban s
  · simp [release,ban_iff,b,Settlement]
  obtain ⟨k,a⟩ := p
  cases k with
  | rn =>
    by_cases hq : Block s
    · simp [release,ban_iff,b,block_iff,hq,Settlement,alternatives_iff s a f hq]
    · simp [release,ban_iff,b,block_iff,hq,Settlement]
  | pad =>
    have r : Reduced s := h.1
    have offered : Feminines.pad s = [.bare,.ngip] := by
      simp [Feminines.pad,Feminines.grant,Feminines.reduced_iff,r]
    cases e : s.rc <;> simp [release,ban_iff,b,verse_iff,r,Settlement,Foot,e,offered,or_comm]

/-- The recorder retains the intermediate body and affix on every outcome. -/
def derive (s : Stem) : List (Pending × Form) :=
  (issue s).flatMap fun p => (release s p).map fun f => (p,f)

def Evidence (s : Stem) (p : Pending) (f : Form) := Anchor s p ∧ Settlement s p f

theorem derive_iff (s : Stem) (p : Pending) (f : Form) :
    (p,f) ∈ derive s ↔ Evidence s p f := by
  rw [derive,List.mem_flatMap]
  constructor
  · rintro ⟨prior,mem,out⟩
    obtain ⟨g,h,e⟩ := List.mem_map.mp out
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have a := (issue_iff s prior).mp mem
    exact ⟨a,(release_iff s prior g a).mp h⟩
  · rintro ⟨a,h⟩
    exact ⟨p,(issue_iff s p).mpr a,List.mem_map.mpr ⟨f,(release_iff s p f a).mpr h,rfl⟩⟩

/-- Every earlier proposal has a continuation, even when ṅīp is prohibited. -/
theorem continues (s : Stem) (p : Pending) (a : Anchor s p) :
    ∃ f, Evidence s p f := by
  by_cases b : Ban s
  · exact ⟨_,a,.inl ⟨b,rfl⟩⟩
  obtain ⟨k,f⟩ := p
  cases k with
  | rn =>
    by_cases c : Block s
    · exact ⟨original s .dap,a,.inr ⟨b,Or.inl ⟨c,Or.inl rfl⟩⟩⟩
    · exact ⟨f,a,.inr ⟨b,Or.inr ⟨c,rfl⟩⟩⟩
  | pad =>
    cases e : s.rc with
    | true => exact ⟨original s .tap,a,.inr ⟨b,Or.inl ⟨e,rfl⟩⟩⟩
    | false => exact ⟨original s .bare,a,.inr ⟨b,Or.inr ⟨e,Or.inr rfl⟩⟩⟩

theorem entry (s : Stem) : RN s ∨ Reduced s ↔ ∃ p, Anchor s p := by
  constructor
  · rintro (r | d)
    · exact ⟨(.rn,primary s),r,(primary_iff _ _).mp rfl⟩
    · exact ⟨(.pad,original s .ngip),d,rfl⟩
  · rintro ⟨⟨k,f⟩,h⟩
    cases k
    · exact .inl h.1
    · exact .inr h.1

def grammar : Pass Stem Pending Form where
  accepts s := RN s ∨ Reduced s
  allows := Evidence
  run := derive
  checked := derive_iff
  progress s := by
    rw [entry]
    exact ⟨fun ⟨p,a⟩ => ⟨p,continues s p a⟩,fun ⟨p,_,a,_⟩ => ⟨p,a⟩⟩

/-- A reading of the result without a guessed intermediate. The last
disjunct for a blocked stem requires the joint 4.1.7 proposal. -/
def RNReading (s : Stem) (f : Form) :=
  (¬Block s ∧ Primary s f) ∨
  (Block s ∧ (f = original s .dap ∨ f = original s .bare ∨
    (s.kind = .bahuvrihi ∧ Coupled ⟨s,f⟩)))

def Reading (s : Stem) (f : Form) :=
  ((RN s ∨ Reduced s) ∧ Ban s ∧ f = original s .bare) ∨
  (¬Ban s ∧ ((RN s ∧ RNReading s f) ∨ (Reduced s ∧ Foot s f)))

-- connects: Panini.Certified.Feminines | Panini.Certified.FeminineDerivations | results | Recover all and only the surviving body and marked affix pairs after the ṛ/n grant, van edit, pād exception, vetoes and selective restoration.
theorem results (s : Stem) (f : Form) : f ∈ grammar.outputs s ↔ Reading s f := by
  rw [Pass.realizes]
  change (∃ p, Evidence s p f) ↔ Reading s f
  constructor
  · rintro ⟨⟨k,g⟩,a,(ban | ⟨nb,h⟩)⟩
    · exact .inl ⟨(entry _).mpr ⟨_,a⟩,ban⟩
    refine .inr ⟨nb,?_⟩
    cases k with
    | pad => exact .inr ⟨a.1,h⟩
    | rn =>
      refine .inl ⟨a.1,?_⟩
      change (Block s ∧ Substitute s g f) ∨ (¬Block s ∧ f = g) at h
      rcases h with ⟨bl,hd | hb | ⟨kind,coupled,_⟩⟩ | ⟨no,rfl⟩
      · exact .inr ⟨bl,.inl hd⟩
      · exact .inr ⟨bl,.inr (.inl hb)⟩
      · exact .inr ⟨bl,.inr (.inr ⟨kind,coupled⟩)⟩
      · exact .inl ⟨no,a.2⟩
  · rintro (⟨domain,ban⟩ | ⟨nb,⟨r,hr⟩ | ⟨red,foot⟩⟩)
    · obtain ⟨p,a⟩ := (entry s).mp domain
      exact ⟨p,a,.inl ban⟩
    · have a : Anchor s (.rn,primary s) := ⟨r,(primary_iff _ _).mp rfl⟩
      rcases hr with ⟨no,prior⟩ | ⟨bl,hd | hb | ⟨kind,coupled⟩⟩
      · exact ⟨(.rn,f),⟨r,prior⟩,.inr ⟨nb,Or.inr ⟨no,rfl⟩⟩⟩
      · exact ⟨_,a,.inr ⟨nb,Or.inl ⟨bl,Or.inl hd⟩⟩⟩
      · exact ⟨_,a,.inr ⟨nb,Or.inl ⟨bl,Or.inr (.inl hb)⟩⟩⟩
      · have right : Primary s f := .inl ⟨r.1,coupled⟩
        exact ⟨(.rn,f),⟨r,right⟩,.inr ⟨nb,Or.inl ⟨bl,Or.inr (.inr ⟨kind,coupled,rfl⟩)⟩⟩⟩
    · exact ⟨(.pad,original s .ngip),⟨red,rfl⟩,.inr ⟨nb,foot⟩⟩

/-- A proposed restoration after either ṅīp veto can be audited with
an arbitrary earlier body *and* an arbitrary earlier affix. The reverse
direction reconstructs the 4.1.5 entry directly from the van spelling. -/
theorem restoration (s : Stem) (prior : Form) (body : List Char) (h : Block s) :
    ((Origin.rn,prior),(body,Offer.ngip)) ∈ grammar.run s ↔
      ¬Ban s ∧ s.kind = .bahuvrihi ∧ Coupled ⟨s,body,.ngip⟩ ∧
      prior = (body,.ngip) := by
  rw [grammar.checked]
  change Evidence s (.rn,prior) (body,.ngip) ↔ _
  constructor
  · rintro ⟨_,⟨_,ab⟩ | ⟨nb,r⟩⟩
    · cases ab
    change (Block s ∧ Substitute s prior (body,.ngip)) ∨
      (¬Block s ∧ (body,Offer.ngip) = prior) at r
    rcases r with ⟨_,ed | eb | ⟨k,c,e⟩⟩ | ⟨n,_⟩
    · cases ed
    · cases eb
    · exact ⟨nb,k,c,e.symm⟩
    · exact False.elim (n h)
  · rintro ⟨nb,k,c,rfl⟩
    have n : Ends s 'n' := by
      obtain ⟨_,p,hp,_⟩ := c
      change s.word.toList = p ++ ['v','a','n'] at hp
      exact ⟨p ++ ['v','a'],by rw [hp,List.append_assoc]; rfl⟩
    have a : Anchor s (.rn,(body,.ngip)) := ⟨⟨h.1,.inr n⟩,Or.inl ⟨h.1,c⟩⟩
    exact ⟨a,.inr ⟨nb,Or.inl ⟨h,Or.inr (.inr ⟨k,c,rfl⟩)⟩⟩⟩

/- Termination follows by finite list operations on the input and a
single flatMap. In fact the ṛ/n and d-final entry routes cannot overlap.
The sole pending candidate can produce at most three final results. -/
theorem disjoint (s : Stem) (r : RN s) : ¬Reduced s := by
  rintro ⟨_,_,p,hp⟩
  have last : s.word.toList.getLast? = some 'd' := by
    rw [← hp]
    simp
  rcases r.2 with ⟨q,h⟩ | ⟨q,h⟩ <;> rw [h] at last <;> simp at last

theorem issue_bound (s : Stem) : (issue s).length ≤ 1 := by
  by_cases r : RN s
  · simp [issue,rn_iff,pad_iff,r,disjoint s r]
  · by_cases d : Reduced s <;> simp [issue,rn_iff,pad_iff,r,d]

private theorem alternative_bound (s : Stem) (prior : Form) :
    (alternatives s prior).length ≤ 3 := by
  have one : (FeminineDerivations.Early.coupled s).length ≤ 1 := by
    unfold FeminineDerivations.Early.coupled
    split <;> simp
  unfold alternatives
  apply Nat.le_trans (List.length_filter_le _ _)
  unfold choices
  split
  · split <;> simp <;> omega
  · decide

theorem release_bound (s : Stem) (p : Pending) : (release s p).length ≤ 3 := by
  obtain ⟨k,g⟩ := p
  unfold release
  split
  · simp
  · cases k with
    | rn =>
      change (if veto s then alternatives s g else [g]).length ≤ 3
      split
      · exact alternative_bound s g
      · simp
    | pad =>
      change (if test Feminines.verse s .tap then [original s .tap]
              else (Feminines.pad s).map (original s)).length ≤ 3
      split
      · simp
      · rw [List.length_map]
        unfold Feminines.pad Feminines.grant
        split <;> decide

theorem bound (s : Stem) : (grammar.run s).length ≤ 3 := by
  change (derive s).length ≤ 3
  unfold derive
  have h := issue_bound s
  cases hi : issue s with
  | nil => simp
  | cons p tail =>
    rw [hi,List.length_cons] at h
    have e : tail = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [e] using release_bound s p

/- Witnesses are marked derivational boundaries, before surface rules. -/
private def many : Stem :=
  {word := "bahudhīvan",kind := .bahuvrihi,suffixName := "kvanip"}
private def feet : Stem :=
  {word := "dvipād",kind := .bahuvrihi,samasanta := some "pāda"}

example : grammar.outputs many =
    [("bahudhīvan".toList,.dap),("bahudhīvan".toList,.bare),
     ("bahudhīvar".toList,.ngip)] := by decide

theorem sharp : ∃ s, (grammar.run s).length = 3 := ⟨many,by decide⟩

example : ((Origin.rn,("bahudhīvan".toList,Offer.ngip)),("bahudhīvar".toList,Offer.ngip))
    ∉ grammar.run many := by decide
example : ((Origin.rn,("bahudhīvar".toList,Offer.dap)),("bahudhīvar".toList,Offer.ngip))
    ∉ grammar.run many := by decide
example : ("bahudhīvan".toList,Offer.ngip) ∉ grammar.outputs many := by decide
example : grammar.outputs {many with suffixName := ""} =
    [("bahudhīvan".toList,.dap),("bahudhīvan".toList,.bare)] := by decide

example : grammar.outputs {word := "śarvan",suffixName := "vanip"} =
    [("śarvar".toList,.ngip)] := by decide
example : grammar.outputs {word := "atirājan",kind := .other} =
    [("atirājan".toList,.ngip)] := by decide
example : grammar.outputs {word := "sīman"} =
    [("sīman".toList,.dap),("sīman".toList,.bare)] := by decide
example : grammar.outputs {word := "suparvan",kind := .bahuvrihi} =
    [("suparvan".toList,.dap),("suparvan".toList,.bare)] := by decide
example : grammar.outputs {word := "svasṛ",citation := "svasṛ"} =
    [("svasṛ".toList,.bare)] := by decide
example : grammar.outputs {word := "pañcan",sat := true} =
    [("pañcan".toList,.bare)] := by decide

example : grammar.outputs {feet with vedic := true} =
    [("dvipād".toList,.bare),("dvipād".toList,.ngip)] := by decide
example : grammar.outputs {feet with rc := true} =
    [("dvipād".toList,.tap)] := by decide
example : grammar.outputs {feet with rc := true,samasanta := none} = [] := by decide
example : grammar.outputs {many with gender := .neuter} = [] := by decide
example : grammar.outputs {many with basis := .other} = [] := by decide

end Panini.Whole.VanStem
