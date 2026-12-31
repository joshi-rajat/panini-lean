import Panini.Whole.Nouns

/-!
# Transport case evidence across stem families

Admit each case on the basis of a construction. The same case
and the same number must reach the affix in the selected family.
Keep each connection between evidence and spelling in the inverse.
-/

namespace Panini.Whole.Nouns
open Batch Integration Grammar
open B063 (Case Count)
open Construction (number_unique)

variable {I : Type}

structure Context (I : Type) where
  facts : I
  noun : Entry
  count : Nat

def Context.ask (i : Context I) (c : Case) : Request := ⟨i.noun,c,i.count⟩

variable (p : Construction I)

def Valid (i : Context I) :=
  i.noun.Available ∧ ∃ n c, Nominal.Numbered i.count n ∧ p.permits i.facts n c

def Eligible (i : Context I) (cn : Paradigm.Cell) (x : Request) :=
  i.noun.Available ∧ Nominal.Numbered i.count cn.2 ∧
    p.permits i.facts cn.2 cn.1 ∧ x = i.ask cn.1

def queries (i : Context I) :=
  if i.noun.check then
    (NumberCase.number? i.count).toList.flatMap fun n =>
      (p.rows i.facts (Roles.nominalCount n)).map fun c => ((c,n),i.ask c)
  else []

theorem selected (i : Context I) (cn : Paradigm.Cell) (x : Request) :
    (cn,x) ∈ queries p i ↔ Eligible p i cn x := by
  rcases cn with ⟨c,n⟩
  simp only [queries,Eligible,available_iff,← Nominal.column,← p.exactRows]
  split
  · rename_i h
    rw [available_iff] at h
    simp [List.mem_flatMap,Option.mem_toList,Option.mem_def,h,and_assoc]
    constructor
    · rintro ⟨m,hm,d,hd,rfl,rfl,rfl⟩
      exact ⟨hm,hd,rfl⟩
    · rintro ⟨hn,hc,rfl⟩
      exact ⟨n,hn,c,hc,rfl,rfl,rfl⟩
  · rename_i h
    rw [available_iff] at h
    simp [h]

def selection : Pass (Context I) Paradigm.Cell Request where
  accepts := Valid p
  allows := Eligible p
  run := queries p
  checked := selected p
  progress i := by
    constructor
    · rintro ⟨a,n,c,h,k⟩
      exact ⟨(c,n),_,a,h,k,rfl⟩
    · rintro ⟨⟨c,n⟩,_,a,h,k,_⟩
      exact ⟨a,n,c,h,k⟩

theorem safe (s : Bool) : (selection p).Feeds (inflect s) := by
  rintro i ⟨c,n⟩ _ ⟨a,h,_,rfl⟩
  exact ⟨a,(Alternating.has_number _).mpr ⟨n,h⟩⟩

abbrev Path := Paradigm.Cell × Request × History

def grammar (s : Bool) : Pass (Context I) Path String :=
  (selection p).chain (inflect s) (safe p s)

theorem total (s : Bool) (i : Context I) :
    (grammar p s).run i ≠ [] ↔ Valid p i := ((grammar p s).productive i).symm

theorem full (s : Bool) (i : Context I) (cn : Paradigm.Cell) (x : Request) (h : History)
    (w : String) : ((cn,x,h),w) ∈ (grammar p s).run i ↔ Eligible p i cn x ∧ Legal x h w :=
  (grammar p s).checked _ _ _

theorem continues (s : Bool) (i : Context I) (cn : Paradigm.Cell) (x : Request)
    (h : Eligible p i cn x) :
    ∃ hist w, ((cn,x,hist),w) ∈ (grammar p s).run i :=
  (selection p).continues (inflect s) (safe p s) ((selected p _ _ _).mpr h)

def citation : History → String
  | .inl t => t.2.1.suffix
  | .inr t => t.citation

theorem issued (x : Request) (h : History) (w : String) (n : Count)
    (k : Nominal.Numbered x.count n) (hw : Legal x h w) :
    citation h = B063.sup x.cas n := by
  rcases x with ⟨e,c,i⟩
  cases e <;> cases h <;> simp only [Legal] at hw
  · rename_i b g t
    obtain ⟨_,m,_,hm,_,eq⟩ := hw.1
    obtain rfl := number_unique k hm
    rw [citation,eq]
    rfl
  · obtain ⟨m,hm,ht,_⟩ := hw
    obtain rfl := number_unique k hm
    exact ht.2.2.2.1

-- connects: Panini.Whole.Cases | Panini.Whole.Alternating | binds | Validate the affix actually used by either inflection strategy with the original rule query, including shared citations and produced alternatives.
theorem binds (d : Cases.Test I) (s : Bool) (i : Context I) (c : Case) (n : Count)
    (x : Request) (h : History) (w : String)
    (run : (((c,n),x,h),w) ∈ (grammar d.plan s).run i) :
    d.accept ⟨i.facts,n,c,citation h⟩ = true := by
  obtain ⟨⟨_,hn,hc,rfl⟩,hw⟩ := (full _ _ _ _ _ _ _).mp run
  rw [issued _ _ _ n hn hw]
  exact (d.agrees _).mpr hc

def readings (facts : I) (entry : Entry) (w : String) :=
  (analyze entry w).filter fun (c,n) => (p.rows facts (Roles.nominalCount n)).contains c

theorem read_iff (i : I) (e : Entry) (w : String) (c : Case) (n : Count) :
    (c,n) ∈ readings p i e w ↔
      (c,n) ∈ analyze e w ∧ p.permits i n c := by simp [readings,p.exactRows]

theorem inverse (s : Bool) (i : Context I) (w : String) (c : Case) (n : Count) :
    (∃ x h, (((c,n),x,h),w) ∈ (grammar p s).run i) ↔
      Nominal.Numbered i.count n ∧ (c,n) ∈ readings p i.facts i.noun w := by
  rw [read_iff]
  simp only [full]
  constructor
  · rintro ⟨_,h,⟨_,hn,hc,rfl⟩,hw⟩
    have mem := ((inflect s).realizes (i.ask c) w).mpr ⟨h,hw⟩
    obtain ⟨m,hm,hr⟩ := (reverse _ _ _).mp mem
    obtain rfl := number_unique hn hm
    exact ⟨hn,hr,hc⟩
  · rintro ⟨hn,hr,hc⟩
    have mem := (reverse s (i.ask c) w).mpr ⟨n,hn,hr⟩
    obtain ⟨h,hw⟩ := ((inflect s).realizes _ _).mp mem
    have a := ((inflect s).progress (i.ask c)).mpr ⟨h,w,hw⟩
    exact ⟨_,h,⟨a.1,hn,hc,rfl⟩,hw⟩

end Panini.Whole.Nouns
