import Panini.Whole.FamilySurvivor
import Panini.Whole.EnaStem

/-!
# When the retained father-in-law still denotes two

Kāśikā at 1.2.71 gives both śvaśurau and śvaśrūśvaśurau. In a discourse
about the pair, either first word can be followed by a masculine
accusative pronoun. Recover the number from the **technical** nominative
ending. Keeping just one stem has not introduced a singular antecedent.
Reusing its suP cell, however, would be wrong even when both words end
in au. A new deictic identification of just the father-in-law is a
different reference even after reduction to the father's stem.

Model assumptions: each source occurrence names one distinct individual.
A principal idam or etad is understood with the first (nominative) joint
description. Its lexical identity is given, its own first spelling is
outside the model. The next pronoun uses that lexeme in the accusative.
We are given the individuals targeted and the two predication IDs.
The latter distinguish a new assertion or instruction from pointing
and a single instruction. Only the pair has been introduced as a unit.
Naming the father alone is stipulated to be a fresh pointing, with
no prior independent mention of him. No other antecedents, feminine
accusatives, compound pronouns, accent realization or external sandhi.
These are two case sites, not a proposed contiguous sentence.

Sources: Kāśikā and Nyāsa on optional retention and order, Kāśikā on
renewal vs one instruction, Laghu-Siddhāntakaumudī on enau, and suP
recitation with the distinct au and auṭ. The two earlier studies give
the individual inflection and the ordinary idam/etad alternations.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.71.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.34.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.2.htm
-/

namespace Panini.Whole.BloodPair

open Batch
open FamilySurvivor (Family Context father Carries)
open B063 (Count)

structure Input where
  group : FamilySurvivor.Input
  lex : B029.Pronoun
  initial : Nat
  current : Nat
  targets : List Nat
  role : Certified.PronounScope.Role := .direct

def Pair (x : Input) :=
  x.targets = [x.group.first.index,x.group.second.index] ∨
  x.targets = [x.group.second.index,x.group.first.index]

def Individual (x : Input) := x.targets = [(father x.group).index]

def Domain (x : Input) :=
  Context x.group ∧ Family x.group ∧ x.role = .direct ∧ (Pair x ∨ Individual x)

abbrev Origin := FamilySurvivor.History
abbrev History := Origin × EnaStem.Trace
abbrev Words := String × String

/-- The two independent permissions on the first site are joint
reference with the family analysis and a full inflection of its carrier. -/
def Earlier (x : Input) (h : Origin) (w : String) :=
  Context x.group ∧ Family x.group ∧
    (∃ b, h.1 = .inLaws b ∧ Carries x.group (.inLaws b) h.2.1) ∧
    Nominal.Licenses h.2.1 h.2.2 w

/-- Semantic criterion for the second site. It mentions neither
occurrence codes in the discourse adapter nor an affix decoder. -/
def Reading (x : Input) : Count → EnaStem.Reading → Prop
  | .du,.renewed => Pair x ∧ x.initial ≠ x.current
  | .du,.citation => Pair x ∧ x.initial = x.current
  | .sg,.citation => Individual x
  | _,_ => False

def Later (x : Input) (t : EnaStem.Trace) (w : String) :=
  x.role = .direct ∧ ∃ n r, Reading x n r ∧
    t = EnaStem.record x.lex r n ∧ w = EnaStem.form x.lex r n

def Derives (x : Input) (z : History) (w : Words) :=
  Earlier x z.1 w.1 ∧ Later x z.2 w.2

def isKin : FamilySurvivor.Trace → Bool
  | .inLaws _ => true
  | .single .. => false

def antecedents (x : Input) :=
  (FamilySurvivor.machine.run x.group).filter fun a => isKin a.1.1

theorem earlier_iff (x : Input) (h : Origin) (w : String) :
    (h,w) ∈ antecedents x ↔ Earlier x h w := by
  rcases h with ⟨r,q,i⟩
  cases r <;> simp [antecedents,FamilySurvivor.run_iff,FamilySurvivor.Derives,
    FamilySurvivor.Permitted,isKin,Earlier,and_assoc]

/-- The effective column is read at the *first* attachment, before
looking at the second pronoun. The same fact holds for both histories. -/
theorem origin_slot {x : Input} {h : Origin} {w : String} (a : Earlier x h w) :
    h.2.2.2.1.num = .du ∧ h.2.2.2.1.suffix = "au" ∧
    B063.readSup h.2.2.2.1.suffix = [(.nom,.du)] := by
  have m := (List.mem_filter.mp ((earlier_iff x h w).mpr a)).1
  have k := (FamilySurvivor.ending x.group h.1 h.2.1 h.2.2 w m).2
  obtain ⟨b,e,_⟩ := a.2.2.1
  rw [e,a.2.1.1.2.1] at k
  exact ⟨k.1,k.2,by rw [k.2]; exact (by decide : B063.readSup "au" = [(.nom,.du)])⟩

def both (x : Input) :=
  x.targets == [x.group.first.index,x.group.second.index] ||
  x.targets == [x.group.second.index,x.group.first.index]

def known (x : Input) := both x || x.targets == [(father x.group).index]

theorem both_iff (x : Input) : both x = true ↔ Pair x := by
  simp [both,Pair]

theorem known_iff (x : Input) : known x = true ↔ Pair x ∨ Individual x := by
  simp [known,both_iff,Individual]

theorem separate {x : Input} (k : Pair x) : ¬ Individual x := by
  rcases k with e|e <;> simp [Individual,e]

/-- This interface admits a uniquely identified nominative dual only.
Zero keeps another citation from silently turning into an accusative. -/
def recovered (s : String) :=
  if B063.readSup s == [(.nom,.du)] then 2 else 0

/-- Local group ID 0 stands for the joint denotation, 1 for the man
alone. These codes are disjoint from the input's index space. -/
def feed (x : Input) (h : Origin) : EnaStem.Input :=
  ⟨x.lex,x.role,[⟨0,x.initial⟩],⟨if both x then 0 else 1,x.current⟩,
    if both x then recovered h.2.2.2.1.suffix else 1⟩

theorem reading_iff {x : Input} {h : Origin} {w : String}
    (a : Earlier x h w) (j : Pair x ∨ Individual x) (n : Count) (r : EnaStem.Reading) :
    Nominal.Numbered (feed x h).count n ∧ EnaStem.Evidence (feed x h) r ↔ Reading x n r := by
  have recovers : recovered h.2.2.2.1.suffix = 2 := by
    simp [recovered,(origin_slot a).2.2]
  rcases j with p|i
  · have m := (both_iff x).mpr p
    cases n <;> cases r <;>
      simp [feed,m,recovers,EnaStem.Evidence,EnaStem.Again,Nominal.Numbered,Reading,p,separate p]
  · have np : ¬ Pair x := fun p => separate p i
    have m := mt (both_iff x).mp np
    cases n <;> cases r <;>
      simp [feed,m,EnaStem.Evidence,EnaStem.Again,Nominal.Numbered,Reading,i,np]

-- connects: Panini.Whole.FamilySurvivor | Panini.Whole.EnaStem | transfer | The attested optional survivor supplies the technical nominative number. Referent identity and predication then determine the accusative column and renewal for every history.
theorem transfer {x : Input} {h : Origin} {w : String}
    (a : Earlier x h w) (j : Pair x ∨ Individual x) (t : EnaStem.Trace) (v : String) :
    (t,v) ∈ EnaStem.run (feed x h) ↔ Later x t v := by
  rw [EnaStem.complete]
  simp only [EnaStem.Derives,Later,← reading_iff a j,and_assoc]
  rfl

def run (x : Input) : List (History × Words) :=
  if known x then
    (antecedents x).flatMap fun a =>
      (EnaStem.run (feed x a.1)).map fun b => ((a.1,b.1),(a.2,b.2))
  else []

theorem reading_target {x : Input} {n : Count} {r : EnaStem.Reading}
    (j : Reading x n r) : Pair x ∨ Individual x := by
  cases n <;> cases r <;> simp [Reading] at j
  · exact .inr j
  · exact .inl j.1
  · exact .inl j.1

-- connects: Panini.Whole.FamilySurvivor | Panini.Whole.EnaStem | exact | A full nominative history and a fresh accusative trace occur together exactly under the family, target and discourse conditions.
theorem exact (x : Input) (z : History) (w : Words) :
    (z,w) ∈ run x ↔ Derives x z w := by
  rcases z with ⟨h,t⟩
  rcases w with ⟨u,v⟩
  simp only [run,List.mem_ite_nil_right,List.mem_flatMap,List.mem_map,
    Prod.mk.injEq,earlier_iff]
  constructor
  · rintro ⟨k,⟨_,_⟩,a,⟨_,_⟩,b,⟨rfl,rfl⟩,rfl,rfl⟩
    have e := (earlier_iff _ _ _).mp a
    exact ⟨e,(transfer e ((known_iff x).mp k) _ _).mp b⟩
  · rintro ⟨a,l⟩
    have k := reading_target l.2.choose_spec.choose_spec.1
    exact ⟨(known_iff x).mpr k,(h,u),(earlier_iff _ _ _).mpr a,(t,v),
      (transfer a k _ _).mpr l,⟨rfl,rfl⟩,rfl,rfl⟩

def lastWord (x : Input) :=
  if both x then
    if x.initial = x.current then (if x.lex = .idam then "imau" else "etau") else "enau"
  else if x.lex = .idam then "imam" else "etam"

theorem predicted {x : Input} (j : Pair x ∨ Individual x) :
    ∃ n r, Reading x n r ∧ EnaStem.form x.lex r n = lastWord x := by
  rcases j with p|i
  · rw [lastWord,if_pos ((both_iff _).mpr p)]
    split
    · rename_i e
      exact ⟨.du,.citation,⟨p,e⟩,by cases x.lex <;> rfl⟩
    · rename_i e
      exact ⟨.du,.renewed,⟨p,e⟩,by cases x.lex <;> rfl⟩
  · have k := mt (both_iff x).mp (fun p => separate p i)
    rw [lastWord,if_neg k]
    exact ⟨.sg,.citation,i,by cases x.lex <;> rfl⟩

/-- Each first spelling can continue, including the unreduced compound. -/
theorem continues {x : Input} {h : Origin} {w : String} (d : Domain x)
    (a : Earlier x h w) : ∃ t, ((h,t),(w,lastWord x)) ∈ run x := by
  obtain ⟨n,r,l,e⟩ := predicted d.2.2.2
  exact ⟨_,(exact x _ _).mpr ⟨a,d.2.2.1,n,r,l,rfl,e.symm⟩⟩

theorem branch {x : Input} (d : Domain x) (b : Bool) :
    ∃ q i t u, (((.inLaws b,q,i),t),(u,lastWord x)) ∈ run x := by
  obtain ⟨q,i,u,m⟩ := FamilySurvivor.continues
    (show FamilySurvivor.Permitted x.group (.inLaws b) from ⟨d.1,d.2.1⟩)
  have a := (earlier_iff x (.inLaws b,q,i) u).mp (List.mem_filter.mpr ⟨m,rfl⟩)
  obtain ⟨t,k⟩ := continues d a
  exact ⟨q,i,t,u,k⟩

theorem progress (x : Input) : Domain x ↔ ∃ h w, Derives x h w := by
  constructor
  · intro d
    obtain ⟨q,i,t,u,m⟩ := branch d false
    exact ⟨_,_,(exact x _ _).mp m⟩
  · rintro ⟨h,w,a,p,n,r,j,_⟩
    exact ⟨a.1,a.2.1,p,reading_target j⟩

def grammar : Pass Input History Words where
  accepts := Domain
  allows := Derives
  run := run
  checked := exact
  progress := progress

/-- Neither reduction nor retaining both names allows a copy of the
old technical suffix. For the pair even the new dual has a distinct
recitation. For the man alone both case and number change. -/
-- connects: Panini.Whole.FamilySurvivor | Panini.Whole.EnaStem | slots | Read the two case histories. Only joint reference preserves number across the nominative and accusative sites.
theorem slots {x : Input} {z : History} {words : Words} (m : (z,words) ∈ run x) :
    z.1.2.2.2.1.suffix = "au" ∧ z.1.2.2.2.1.suffix ≠ z.2.affix ∧
    (z.1.2.2.2.1.num = z.2.num ↔ Pair x) ∧
    ((Pair x ∧ z.2.affix = "auṭ") ∨ (Individual x ∧ z.2.affix = "am")) := by
  rcases z with ⟨h,t⟩
  obtain ⟨a,_,n,r,j,e,_⟩ := (exact _ _ _).mp m
  obtain ⟨c,s,_⟩ := origin_slot a
  change h.2.2.2.1.num = .du at c
  change h.2.2.2.1.suffix = "au" at s
  change t = EnaStem.record x.lex r n at e
  subst t
  cases n <;> cases r <;> simp [Reading] at j
  · have np : ¬ Pair x := fun p => separate p j
    simp [s,c,EnaStem.record, B063.sup,j,np]
  · simp [s,c,EnaStem.record, B063.sup,j.1]
  · simp [s,c,EnaStem.record, B063.sup,j.1]

/-- The attested nominative pair cannot come from the mixed-neuter
part of FamilySurvivor. This lets us count the surviving histories. -/
private theorem excludes {x : Input} (d : Domain x) (t : Certified.WordIdentity.Item)
    (v : Bool) : ¬ FamilySurvivor.Survivor x.group t v := by
  intro p
  obtain ⟨a,m,f⟩ := d.2.1.2.2.1
  have e := p.1.1 a m
  rw [f] at e
  contradiction

theorem first_words (x : Input) (d : Domain x) :
    (antecedents x).map Prod.snd = ["śvaśurau","śvaśrūśvaśurau"] := by
  have all : antecedents x = FamilySurvivor.machine.run x.group := by
    apply List.filter_eq_self.mpr
    rintro ⟨⟨r,q,i⟩,w⟩ m
    cases r with
    | inLaws => rfl
    | single t v =>
      exact False.elim (excludes d t v ((FamilySurvivor.run_iff _ _ _).mp m).1.1.2)
  have no (t : Certified.WordIdentity.Item) (v : Bool) :
      FamilySurvivor.reduced x.group t v = false :=
    Bool.eq_false_iff.mpr (mt (FamilySurvivor.reduced_iff _ _ _ d.1).mp (excludes d t v))
  have props : FamilySurvivor.proposals x.group = [.inLaws false,.inLaws true] := by
    simp [FamilySurvivor.proposals,(FamilySurvivor.context_iff _).mpr d.1,
      FamilySurvivor.trials,FamilySurvivor.Input.members,d.2.1.1.1,
      FamilySurvivor.test,no,FamilySurvivor.paired_iff,d.2.1]
  have rq (b : Bool) : FamilySurvivor.request x.group (.inLaws b) =
      ⟨if b then "śvaśrūśvaśura" else "śvaśura",.masc,.nom,2⟩ := by
    apply (FamilySurvivor.carries_iff _ _ _ ⟨d.1,d.2.1⟩).mp
    cases b <;> simp [Carries,d.2.1.1.2.1]
  rw [all]
  change FamilySurvivor.machine.outputs x.group = _
  rw [FamilySurvivor.machine,Pass.outputs_chain]
  simp only [Pass.outputs,FamilySurvivor.selection,props,List.map_cons,List.map_nil,rq,
    List.flatMap_cons,List.flatMap_nil]
  decide +kernel

/-- No count is supplied to the second grammar by the caller. The
recovered count and one discourse comparison suffice for a singleton. -/
theorem continuation {x : Input} (d : Domain x) {h : Origin} {w : String}
    (a : Earlier x h w) :
    ∃ t, EnaStem.run (feed x h) = [(t,lastWord x)] := by
  obtain ⟨n,r,l,e⟩ := predicted d.2.2.2
  obtain ⟨k,g⟩ := (reading_iff a d.2.2.2 n r).mpr l
  exact ⟨_,(EnaStem.realized (feed x h) n r d.2.2.1 k g).trans
    (by rw [← e]; rfl)⟩

theorem words (x : Input) (d : Domain x) :
    grammar.outputs x = [("śvaśurau",lastWord x),("śvaśrūśvaśurau",lastWord x)] := by
  have lift (l : List (Origin × String)) (k : ∀ z ∈ l, Earlier x z.1 z.2) :
      ((l.flatMap fun a => (EnaStem.run (feed x a.1)).map fun b =>
        ((a.1,b.1),(a.2,b.2))).map Prod.snd) =
      (l.map Prod.snd).map fun w => (w,lastWord x) := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      obtain ⟨t,r⟩ := continuation d (k z (by simp))
      have e := ih (fun s m => k s (List.mem_cons_of_mem _ m))
      simp only [List.flatMap_cons,r,List.map_cons,List.map_nil,List.cons_append,
        List.nil_append,e]
  change (run x).map Prod.snd = _
  rw [run,if_pos ((known_iff _).mpr d.2.2.2),
    lift _ (fun z m => (earlier_iff x z.1 z.2).mp m),first_words x d]
  rfl

/-- A finite antecedent scan and one pronoun pass per retained history.
There are exactly two histories on the domain and none outside it. -/
theorem size (x : Input) : ((run x).length = 2 ↔ Domain x) ∧
    (run x = [] ↔ ¬ Domain x) := by
  have p : Domain x ↔ run x ≠ [] := grammar.productive x
  by_cases d : Domain x
  · have k := congrArg List.length (words x d)
    change ((run x).map Prod.snd).length = 2 at k
    rw [List.length_map] at k
    simp [k,d,p.mp d]
  · have e : run x = [] := Classical.byContradiction fun h => d (p.mpr h)
    simp [e,d]

private theorem enau (x : Input) :
    lastWord x = "enau" ↔ Pair x ∧ x.initial ≠ x.current := by
  rw [lastWord,← both_iff]
  cases both x <;> cases x.lex <;> by_cases e : x.initial = x.current <;> simp [e]

/-- This inversion rules out treating a singular deictic reference to
the surviving man as renewal of the group, even with a new predication. -/
theorem renewed_iff (x : Input) (u : String) :
    (u,"enau") ∈ grammar.outputs x ↔
      Context x.group ∧ Family x.group ∧ x.role = .direct ∧ Pair x ∧
      x.initial ≠ x.current ∧ (u = "śvaśurau" ∨ u = "śvaśrūśvaśurau") := by
  constructor
  · intro m
    obtain ⟨_,h⟩ := (grammar.realizes x _).mp m
    have d := (progress x).mpr ⟨_,_,h⟩
    rw [words x d] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    rcases m with ⟨k,e⟩|⟨k,e⟩
    · obtain ⟨p,n⟩ := (enau x).mp e.symm
      exact ⟨d.1,d.2.1,d.2.2.1,p,n,.inl k⟩
    · obtain ⟨p,n⟩ := (enau x).mp e.symm
      exact ⟨d.1,d.2.1,d.2.2.1,p,n,.inr k⟩
  · rintro ⟨c,f,r,p,n,k⟩
    rw [words x ⟨c,f,r,.inl p⟩,(enau x).mpr ⟨p,n⟩]
    simpa using k

private def man : Certified.WordIdentity.Item :=
  { index := 17, stem := "śvaśura", slot := (.nom,.du), gender := some .masc,
    kin := .fatherInLaw, basis := "śvaśura" }

private def woman : Certified.WordIdentity.Item :=
  { index := 23, stem := "śvaśrū", slot := (.nom,.du), gender := some .fem,
    kin := .motherInLaw, basis := "śvaśrū" }

private def scene : Input :=
  { group := {first := woman,second := man}, lex := .idam,
    initial := 4, current := 5, targets := [17,23] }

theorem witness :
    Domain scene ∧ ∃ h, Derives scene h ("śvaśurau","enau") ∧
      h.1.1 = .inLaws false ∧ h.1.2.2.2.1.suffix = "au" ∧
      h.2.affix = "auṭ" ∧ h.2.change.base = "ena" := by
  have m : ("śvaśurau","enau") ∈ grammar.outputs scene := by decide +kernel
  obtain ⟨h,a⟩ := (grammar.realizes scene _).mp m
  have audit : ∀ z ∈ run scene, z.2 = ("śvaśurau","enau") →
      z.1.1.1 = .inLaws false ∧ z.1.1.2.2.2.1.suffix = "au" ∧
      z.1.2.affix = "auṭ" ∧ z.1.2.change.base = "ena" := by decide +kernel
  exact ⟨(progress _).mpr ⟨_,_,a⟩,h,a,audit (h,_) ((exact _ _ _).mpr a) rfl⟩

theorem controls :
    grammar.outputs scene = [("śvaśurau","enau"),("śvaśrūśvaśurau","enau")] ∧
    grammar.outputs {scene with current := 4} =
      [("śvaśurau","imau"),("śvaśrūśvaśurau","imau")] ∧
    grammar.outputs {scene with targets := [23,17],current := 4,lex := .etad} =
      [("śvaśurau","etau"),("śvaśrūśvaśurau","etau")] ∧
    grammar.outputs {scene with targets := [17]} =
      [("śvaśurau","imam"),("śvaśrūśvaśurau","imam")] ∧
    grammar.outputs {scene with targets := [23]} = [] ∧
    grammar.outputs {scene with targets := [17,17]} = [] ∧
    grammar.outputs {scene with targets := [17,51]} = [] ∧
    grammar.outputs {scene with role := .name} = [] ∧
    grammar.outputs {scene with group :=
      {first := man, second := {woman with slot := (.acc,.du)}}} = [] ∧
    recovered "auṭ" = 0 := by decide +kernel

end Panini.Whole.BloodPair
