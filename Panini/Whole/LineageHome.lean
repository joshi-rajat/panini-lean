import Panini.Whole.HonorClan
import Panini.Whole.PairLoss
import Panini.Whole.SeparationCase

/-!
# Singling someone out among the descendants of Upaka or Lamaka

One primary genitive, one free masculine plural gotra expression. Each
mention refers to a person with a pedigree on this very line. The group
meant here is all the mentioned men for whom the speaker has the direct
gotra reading. This is a query about that subgroup, not a rule for mixed
groups. Multiple mentions count once. The speaker supplies complete kin
records, speech intent, the intended criterion and its extension. The
founder is a lexical identity and must match the genitive citation.

HonorClan takes one pedigree. PairLoss starts with a count and a case.
SeparationCase starts with a noun and a comparison class. Here none of
grade, count, comparison class, derivative stem or case is an input.
The computed extension controls *both* the plural loss and the contrast
that licenses the outer cases. A person on a young-only reading cannot
provide the missing third bearer or the missing contrasting individual.

Kāśikā on the two members of naḍādi and the primary gotra phak
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.99.htm
Pedigree and register as in HonorClan, including optional gotra in blame
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.163.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.167.htm
The two free alternatives in distinction to the listed dvandva
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.69.htm
The class from which a part is distinguished takes genitive or locative
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.41.htm

No compounds, feminine derivatives, other founders, follow-on derivatives,
collective reference, competing case governors or external junction.
Only the class noun at pause is generated. Examples compose the cited
readings and are not offered as quotations.
-/

namespace Panini.Whole.LineageHome

open Batch Certified
open B063 (Case Count)
open FamilyNames (Frame Descent)
open PairLoss (Founder key)

structure Input where
  founder : Founder
  frame : Frame
  mentions : List Nat
  kin : Nat → Lineage.Pedigree
  tone : Lineage.Tone := .plain
  facts : List (Nat × SeparationCase.Attribute)
  criterion : SeparationCase.Attribute

def person (x : Input) (i : Nat) : HonorClan.Request :=
  {frame := x.frame, kin := x.kin i, tone := x.tone,
   cite := fun w => B070.render w.base .phak}

/-- Only the primary phak path is read. The citation supplied to the
other, young continuation has no role in the criterion below. -/
def direct (f : Founder) : HonorClan.Result → Bool
  | .person .gotra a none => a == (key f,.phak)
  | _ => false

private theorem direct_iff (f : Founder) (v : HonorClan.Result) :
    direct f v = true ↔ v = .person .gotra (key f,.phak) none := by
  cases v with
  | species => simp [direct]
  | person g a c => cases g <;> cases c <;> simp [direct]

def admits (x : Input) (i : Nat) :=
  (x.kin i).male && x.frame.stem == key x.founder &&
    (HonorClan.run (person x i)).any (direct x.founder)

def Qualified (x : Input) (i : Nat) :=
  x.frame.stem = key x.founder ∧ Descent x.frame ∧ (x.kin i).male = true ∧
  Lineage.Later (x.kin i) 2 ∧ (¬ HonorClan.Mandatory (x.kin i) ∨ x.tone = .blame)

def group (x : Input) (n : Nat) : PairLoss.Group :=
  {frame := x.frame, counted := x.frame.head, size := n}

-- connects: Panini.Whole.HonorClan | Panini.Whole.PairLoss | bearer_iff | The individual rank and the actual winner have to reach the free phak slot of this same genitive.
theorem bearer_iff (x : Input) (i : Nat) : admits x i = true ↔ Qualified x i := by
  have path : (HonorClan.run (person x i)).any (direct x.founder) = true ↔
      HonorClan.Result.person .gotra (key x.founder,.phak) none ∈
        HonorClan.run (person x i) := by
    simp [List.any_eq_true,direct_iff]
  rw [admits,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,path,HonorClan.derivation]
  constructor
  · rintro ⟨⟨m,s⟩,⟨_,d,r⟩,_⟩
    exact ⟨s,d,m,r⟩
  · rintro ⟨s,d,m,r⟩
    refine ⟨⟨m,s⟩,⟨rfl,d,r⟩,?_,?_⟩
    · have same : HonorClan.primary (person x i) .gotra =
          PairLoss.ancestry (group x 0) := by
        simp [HonorClan.primary,HonorClan.twice,person,m,PairLoss.ancestry,group]
      have g := (PairLoss.phak_iff x.founder (group x 0)).mpr ⟨s,d,rfl⟩
      rw [PairLoss.grant,Bool.and_eq_true,List.contains_iff_mem,Descendant.selected] at g
      rw [same]
      exact g.2.2
    · simp [HonorClan.Continuation]

def pool (x : Input) := x.mentions.filter (admits x)
def count (x : Input) := (Unknown.unique (pool x)).length
def Member (x : Input) (i : Nat) := i ∈ x.mentions ∧ Qualified x i

theorem pool_iff (x : Input) (i : Nat) : i ∈ pool x ↔ Member x i := by
  rw [pool,List.mem_filter,bearer_iff]
  rfl

/-- Extensional cardinality, independent of the filtering order. -/
def Size (x : Input) (n : Nat) :=
  ∃ l : List Nat, l.Nodup ∧ (∀ i, i ∈ l ↔ Member x i) ∧ l.length = n

def Plural (x : Input) := ∃ n, Size x n ∧ 3 ≤ n

def Split (x : Input) :=
  (∃ i, Member x i ∧ (i,x.criterion) ∈ x.facts) ∧
  (∃ j, Member x j ∧ (j,x.criterion) ∉ x.facts)

def Domain (x : Input) := Plural x ∧ Split x

def compareAt (x : Input) (s : String) : SeparationCase.Input :=
  ⟨pool x,x.facts,x.criterion,.ordinary s .masc⟩

theorem size_iff (x : Input) (n : Nat) : Size x n ↔ count x = n := by
  have h := SeparationCase.size_iff (compareAt x x.frame.stem) n
  simp only [SeparationCase.Size,compareAt,pool_iff] at h
  exact h

theorem plural_iff (x : Input) : Plural x ↔ 3 ≤ count x := by
  simp [Plural,size_iff]

theorem split_iff (x : Input) (s : String) :
    SeparationCase.Contrast (compareAt x s) ↔ Split x := by
  simp only [SeparationCase.Contrast,compareAt,pool_iff,Split]

theorem supported_iff (x : Input) :
    PairLoss.Supported x.founder (group x (count x)) ↔ Plural x := by
  rw [plural_iff]
  constructor
  · exact fun h => h.2.1
  · intro h
    have ne : Unknown.unique (pool x) ≠ [] := by
      intro e
      simp [count,e] at h
    obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨_,s,d,_⟩ := (pool_iff x i).mp ((Unknown.mem_unique ..).mp m)
    exact ⟨⟨s,d,rfl⟩,h,rfl⟩

def options (x : Input) :=
  PairLoss.choices (.free x.founder) (group x (count x))

theorem options_iff (x : Input) (k : Bool) : k ∈ options x ↔ Plural x := by
  rw [options,PairLoss.choices_iff]
  exact (and_iff_left (Or.inl rfl)).trans (supported_iff x)

/-- Independent readings of the four unaccented citations. -/
def citation : Founder → Bool → String
  | .upaka,false => "upaka"
  | .upaka,true => "aupakāyana"
  | .lamaka,false => "lamaka"
  | .lamaka,true => "lāmakāyana"

private theorem spells (f : Founder) (k : Bool) :
    PairLoss.shape f k = citation f k := by cases f <;> cases k <;> rfl

def site (x : Input) (c : Case) : PairLoss.Input :=
  ⟨.single x.founder (group x (count x)),c⟩

def nominal (x : Input) (k : Bool) (c : Case) : Nominal.Request :=
  ⟨citation x.founder k,.masc,c,count x⟩

theorem formed {x : Input} (p : Plural x) (k : Bool) (c : Case) :
    PairLoss.Formed (site x c) ⟨k,none,k⟩ (nominal x k c) := by
  rw [← PairLoss.formed_iff,site,PairLoss.single_forms _ _ _ ((supported_iff x).mpr p)]
  cases k
  · exact List.mem_cons.mpr (.inl (by rw [nominal,← spells]; rfl))
  · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (by rw [nominal,← spells]; rfl)))

abbrev Trace := Bool × Bool × String × (Case × Count) × String

/-- Store the survival bit, the independently computed vṛddha test, the
actual input stem, the case-number cell and the issued suP citation. -/
def continueAt (x : Input) (k : Bool) : List (Trace × String) :=
  let phones := PairLoss.phones x.founder k
  let s := Integration.Nasal.spell phones
  (SeparationCase.run (compareAt x s)).map fun p =>
    ((k,PairLoss.mark phones,s,p.1.1,Nouns.citation p.1.2.2),p.2)

def run (x : Input) := (options x).flatMap (continueAt x)

private theorem route_iff (x : Input) (k m : Bool) (s : String) (c : Case)
    (n : Count) (a w : String) :
    ((k,m,s,(c,n),a),w) ∈ run x ↔
      Plural x ∧ m = k ∧ s = citation x.founder k ∧
        SeparationCase.Witness (compareAt x s) c n a w := by
  simp only [run,List.mem_flatMap,continueAt,PairLoss.mark_eq,PairLoss.spell_phones,
    spells,List.mem_map,Prod.exists,Prod.mk.injEq,options_iff]
  constructor
  · rintro ⟨_,p,_,_,r,t,_,h,⟨rfl,rfl,rfl,⟨rfl,rfl⟩,rfl⟩,rfl⟩
    exact ⟨p,rfl,rfl,r,t,h,rfl⟩
  · rintro ⟨p,hm,rfl,r,t,h,rfl⟩
    subst m
    exact ⟨k,p,c,n,r,t,w,h,⟨rfl,rfl,rfl,⟨rfl,rfl⟩,rfl⟩,rfl⟩

def Ending (c : Case) (a : String) :=
  (c = .gen ∧ a = "ām") ∨ (c = .loc ∧ a = "sup")

def Evidence (x : Input) (t : Trace) (w : String) :=
  let (k,m,s,(c,n),a) := t
  Domain x ∧ m = k ∧ s = citation x.founder k ∧ n = Count.pl ∧
    Ending c a ∧ (c,Count.pl) ∈ Grammar.Paradigm.analyze s .masc w

private theorem col {x : Input} (p : Plural x) (s : String) (n : Count) :
    SeparationCase.Column (compareAt x s) n ↔ n = .pl := by
  rw [SeparationCase.column_iff]
  change Nominal.Numbered (count x) n ↔ _
  have h := (plural_iff x).mp p
  cases n <;> simp [Nominal.Numbered] <;> omega

-- connects: Panini.Whole.PairLoss | Panini.Whole.SeparationCase | complete | The very men counted for optional phak loss form the standard of comparison under both case readings of each surviving citation.
theorem complete (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Evidence x t w := by
  obtain ⟨k,m,s,⟨c,n⟩,a⟩ := t
  rw [route_iff,SeparationCase.complete,split_iff]
  by_cases p : Plural x
  · rw [col p]
    cases n <;> simp [Evidence,Domain,p,SeparationCase.Mark,Ending,compareAt,
      Nouns.analyze,and_assoc,and_left_comm,and_comm]
  · simp [p,Evidence,Domain]

/-- Reconstruct an entire free lineage derivation on the same head and
actual outer case, including the word at pause. The number has been
inferred from the pedigree analysis, with no caller-supplied size. -/
theorem replay {x : Input} {k m : Bool} {s : String} {c : Case} {n : Count} {a w : String}
    (h : ((k,m,s,(c,n),a),w) ∈ run x) :
    ∃ u, ((⟨k,none,m⟩,⟨s,.masc,c,count x⟩,u),w) ∈ PairLoss.grammar.run (site x c) := by
  obtain ⟨⟨p,_⟩,hm,rfl,_,_,read⟩ := (complete x _ w).mp h
  subst m
  obtain ⟨u,license⟩ := (Nominal.inverse (nominal x k c) w).mpr
    ⟨.pl,(plural_iff x).mp p,read⟩
  exact ⟨u,(PairLoss.sound_complete ..).mpr ⟨formed p k c,license⟩⟩

-- connects: Panini.Whole.PairLoss | Panini.Whole.SeparationCase | per_branch | Both the retained and lost branches reach each permitted ending of the same comparison group.
theorem per_branch (x : Input) (k : Bool) (c : Case) (a : String) :
    (∃ w, ((k,k,citation x.founder k,(c,.pl),a),w) ∈ run x) ↔ Domain x ∧ Ending c a := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨d,_,_,_,e,_⟩ := (complete x _ w).mp h
    exact ⟨d,e⟩
  · rintro ⟨⟨p,d⟩,e⟩
    have av := (PairLoss.nominal_site _ _ _ (formed p k c)).1
    obtain ⟨w,h⟩ := (SeparationCase.progress (compareAt x (citation x.founder k))
      c .pl a).mpr ⟨av,(split_iff ..).mpr d,(col p ..).mpr rfl,.inr ⟨rfl,e⟩⟩
    exact ⟨w,(route_iff ..).mpr ⟨p,rfl,rfl,h⟩⟩

/-- The two partitive readings cannot collapse to one surface form for
the same stem. The free loss itself requires more than the two persons
that a genitive-locative collision would force. -/
theorem distinct_cases {x : Input} {k m : Bool} {s a w : String}
    (h : ((k,m,s,(.gen,.pl),a),w) ∈ run x) :
    ¬ ∃ j v b, ((j,v,s,(.loc,.pl),b),w) ∈ run x := by
  rintro ⟨j,v,b,h'⟩
  obtain ⟨p,_,_,r,t,m₁,_⟩ := (route_iff ..).mp h
  obtain ⟨_,_,_,r',t',m₂,_⟩ := (route_iff ..).mp h'
  have size := ((SeparationCase.collision (compareAt x s) w).mp
    ⟨⟨.pl,r,t,m₁⟩,⟨.pl,r',t',m₂⟩⟩).2.1
  have eq : count x = 2 := (SeparationCase.size_iff ..).mp size
  have large := (plural_iff x).mp p
  omega

theorem progress (x : Input) : run x ≠ [] ↔ Domain x := by
  constructor
  · intro h
    obtain ⟨⟨t,w⟩,m⟩ := List.exists_mem_of_ne_nil _ h
    exact ((complete x t w).mp m).1
  · intro d
    obtain ⟨_,h⟩ := (per_branch x false .gen "ām").mpr ⟨d,.inl ⟨rfl,rfl⟩⟩
    exact List.ne_nil_of_mem h

def grammar : Pass Input Trace String where
  accepts := Domain
  allows := Evidence
  run := run
  checked := complete
  progress x := by
    rw [← progress]
    constructor
    · intro h
      obtain ⟨⟨t,w⟩,m⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨t,w,(complete ..).mp m⟩
    · rintro ⟨t,w,h⟩
      exact List.ne_nil_of_mem ((complete x t w).mpr h)

/-- One HonorClan scan per mention, with at most 218 results each.
The remaining scans are structural on finite rosters and facts. Both
free states feed exactly two histories apiece. No search restarts. -/
theorem four {x : Input} (h : Domain x) : (run x).length = 4 := by
  have menu : options x = [false,true] :=
    PairLoss.viable (.free x.founder) _ ((supported_iff x).mpr h.1)
  have two (k : Bool) : (continueAt x k).length = 2 := by
    simp only [continueAt,List.length_map,PairLoss.spell_phones,spells]
    exact SeparationCase.two_histories _
      (PairLoss.nominal_site _ _ _ (formed h.1 k .gen)).1 ((split_iff ..).mpr h.2)
  simp [run,menu,two]

theorem bound (x : Input) : (run x).length ≤ 4 := by
  by_cases h : run x = []
  · simp [h]
  · exact Nat.le_of_eq (four ((progress x).mp h))

private def youth : Lineage.Pedigree :=
  ⟨some 3,true,true,20,2,[⟨.forebear,true,true,49,3,true⟩]⟩

private def sample : Input :=
  {founder := .upaka, frame := {stem := "upaka"}, mentions := [4,5,6,4,7],
   kin := fun i => if i == 7 then youth else ⟨some 2,true,true,23,2,[]⟩,
   facts := [(4,.quality,1)], criterion := (.quality,1)}

theorem witnesses :
    count sample = 3 ∧
    grammar.outputs sample = ["upakānām","upakeṣu","aupakāyanānām","aupakāyaneṣu"] ∧
    grammar.outputs {sample with founder := .lamaka,frame.stem := "lamaka"} =
      ["lamakānām","lamakeṣu","lāmakāyanānām","lāmakāyaneṣu"] := by
  exact ⟨rfl,rfl,rfl⟩

theorem controls :
    run {sample with mentions := [4,5,5,7]} = [] ∧
    run {sample with facts := [(7,.quality,1)]} = [] ∧
    run {sample with frame.sense := .possession} = [] ∧
    run {sample with founder := .lamaka} = [] ∧
    grammar.outputs {sample with mentions := [4,5,5,7],tone := .blame} =
      grammar.outputs sample := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.LineageHome
