import Panini.Whole.DeclParty
import Panini.Whole.DeclReading
import Panini.Whole.VerbTail

/-!
# An unknown argument, an adverb and a final finite word

Extend VowelClause to the six ordinary roles and both regular short-a
genders, without a supplied stem, a numbered cell or word boundaries.
All 42 cells can be proposed by the nominal reader. The role plan
has no genitive. Only a nominative must agree with the active verb.
Both decisions are derived below from the actual case and verb passes.
Other arguments are silent. The semantic roles are possibilities,
without a valency or plausibility check. The printed result is as in
VowelPrint, at the point before any additional edits across the
adverb and the paused finite word.
-/
namespace Panini.Whole.DeclClause
open Batch Grammar Certified
open B063 (Case Count)
open Paradigm (Gender)
open CaseAssignment (Role)
open DeclParty (View Coherent row)
open DeclParse (Reading)
open Sight (Event)
open Nominal (Numbered)
open VowelClause (size)

def run (v : View) (stem : String) (g : Gender) (a : FordAdverb.Request)
    (e : Event) (t : Tense.Calendar) :=
  (VowelVerb.run e t v.actor.id v.actor.count).flatMap fun verb =>
    (DeclParty.run v stem g a).map (· ++ verb)

theorem forward (v : View) (stem : String) (g : Gender) (a : FordAdverb.Request)
    (e : Event) (t : Tense.Calendar) (w : String) :
    w ∈ run v stem g a e t ↔ Tense.Present t ∧ FordAdverb.Suitable a ∧ Coherent v ∧
      ∃ p b n m, stem = b ++ "a" ∧ Numbered v.focus.count n ∧ Numbered v.actor.count m ∧
        VerbTail.read w = some (p,e,m) ∧
        (⟨b,g,row v.role,n,a.cue⟩ : Reading) ∈ DeclParse.read p := by
  simp only [run,List.mem_flatMap,List.mem_map,DeclParty.read_iff,
    VowelVerb.run_iff,VowelVerb.parse_iff,VerbTail.read_iff]
  constructor
  · rintro ⟨_,⟨u,m,h,rfl⟩,p,⟨a1,g1,b,n,j,k,r⟩,rfl⟩
    exact ⟨u,a1,g1,p,b,n,m,j,k,h,rfl,r⟩
  · rintro ⟨u,a1,g1,p,b,n,m,j,k,h,rfl,r⟩
    exact ⟨_,⟨u,m,h,rfl⟩,p,⟨a1,g1,b,n,j,k,r⟩,rfl⟩

def Fits (r : Reading) (m : Count) := r.cas ≠ .gen ∧ (r.cas = .nom → r.num = m)

instance (r : Reading) (m : Count) : Decidable (Fits r m) := by unfold Fits; infer_instance

abbrev Answer := Reading × Event × Count

def read (w : String) : List Answer :=
  (VerbTail.read w).toList.flatMap fun p =>
    ((DeclParse.read p.1).filter fun r => decide (Fits r p.2.2)).map fun r => (r,p.2)

theorem read_iff (w : String) (r : Reading) (e : Event) (m : Count) :
    (r,e,m) ∈ read w ↔
      ∃ p, VerbTail.read w = some (p,e,m) ∧ r ∈ DeclParse.read p ∧ Fits r m := by
  simp only [read,List.mem_flatMap,Option.mem_toList,List.mem_map,List.mem_filter,
    decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨p,y,k⟩,a,u,⟨h,g⟩,rfl,z⟩
    cases z
    exact ⟨p,a,h,g⟩
  · rintro ⟨p,a,h,g⟩
    exact ⟨(p,e,m),a,r,⟨h,g⟩,rfl,rfl⟩

theorem distinct (w : String) : (read w).Nodup := by
  unfold read
  cases VerbTail.read w with
  | none => simp
  | some p =>
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact List.pairwise_map.mpr (((DeclParse.nodup p.1).filter _).imp
      fun ne h => ne (congrArg Prod.fst h))

theorem role {d : Case} {k m : Count} {v : View}
    (a : Coherent v) (r : row v.role = d) (b : Numbered v.focus.count k)
    (c : Numbered v.actor.count m) : d ≠ .gen ∧ (d = .nom → k = m) := by
  subst d
  rcases v with ⟨_,x,y,l⟩
  have f := a.2.2
  cases l <;> simp [row,Arguments.row] at f ⊢
  subst y
  exact Construction.number_unique b c

def scene (r : Role) (n m : Count) : View :=
  ⟨0,⟨0,size m⟩,⟨if r = .agent then 0 else 1,size n⟩,r⟩

theorem witness {r : Reading} {m : Count} (f : Fits r m) :
    ∃ v : View, Coherent v ∧ row v.role = r.cas ∧ Numbered v.focus.count r.num ∧
      Numbered v.actor.count m := by
  have nsize (k : Count) : Numbered (size k) k := by cases k <;> simp [Numbered,size]
  have pos (k : Count) : 0 < size k := by cases k <;> decide
  have ex : ∃ y, row y = r.cas := by
    have k := f.1
    cases h : r.cas
    · exact ⟨.agent,rfl⟩
    · exact ⟨.object,rfl⟩
    · exact ⟨.instrument,rfl⟩
    · exact ⟨.recipient,rfl⟩
    · exact ⟨.source,rfl⟩
    · exact (k h).elim
    · exact ⟨.locus,rfl⟩
  obtain ⟨y,j⟩ := ex
  refine ⟨scene y r.num m,?_,j,nsize _,nsize _⟩
  cases y <;> simp [Coherent,scene,pos]
  rw [f.2 j.symm]

def Possible (t : Tense.Calendar) (w : String) (r : Reading) (e : Event) (m : Count) :=
  ∃ (v : View) (a : FordAdverb.Request), row v.role = r.cas ∧ a.cue = r.cue ∧
    Numbered v.focus.count r.num ∧ Numbered v.actor.count m ∧
    w ∈ run v (r.base ++ "a") r.gender a e t

-- connects: Panini.Whole.DeclParty | Panini.Whole.VerbTail | inverse | Reconstruct every reading from a single actant, an adverb and a finite verb, including agreement at the case selected for the actual actor.
theorem inverse (t : Tense.Calendar) (w : String) (r : Reading) (e : Event) (m : Count) :
    Possible t w r e m ↔ Tense.Present t ∧ (r,e,m) ∈ read w := by
  rw [read_iff]
  constructor
  · rintro ⟨v,a,j,g,u,f,h⟩
    obtain ⟨time,_,co,p,b,n,k,s,x,y,h1,h2⟩ := (forward ..).mp h
    have eq : r.base = b := by
      have z := congrArg String.data s
      simp only [String.data_append] at z
      exact String.ext (List.append_cancel_right z)
    subst b
    rw [Construction.number_unique x u, j, g] at h2
    rw [Construction.number_unique y f] at h1
    exact ⟨time,p,h1,h2,role co j u f⟩
  · rintro ⟨time,p,h1,h2,f⟩
    obtain ⟨v,co,j,k,b⟩ := witness f
    refine ⟨v,VowelScene.plain r.cue,j,rfl,k,b,(forward ..).mpr
      ⟨time,VowelScene.genuine _,co,p,r.base,r.num,m,rfl,k,b,h1,?_⟩⟩
    rw [j]
    exact h2

def Same (r u : Reading) :=
  DeclAmbiguity.Match r.base r.gender r.cas r.num u.base u.gender u.cas u.num

/-- Once one reading has been certified we need no new word cuts.
Check only the candidate's spelling, its role and agreement, and
the morphological class of the observed ending. -/
-- connects: Panini.Whole.DeclAmbiguity | Panini.Whole.DeclParty | alternatives | The character string can hide a change of stem only in the ebhyo class, and can never hide a change of predicate.
theorem alternatives {t : Tense.Calendar} {w : String} {r : Reading} {e : Event} {m : Count}
    (h : Possible t w r e m) (u : Reading) (f : Event) (k : Count) :
    Possible t w u f k ↔ e = f ∧ m = k ∧ r.cue = u.cue ∧
      Nominal.BaseOf (u.base ++ "a") u.base ∧ Fits u k ∧ Same r u := by
  obtain ⟨p,a⟩ := (inverse ..).mp h
  obtain ⟨pre,b,c,_⟩ := (read_iff ..).mp a
  have y := ((DeclParse.exact ..).mp c).2
  rw [inverse,and_iff_right p,read_iff]
  constructor
  · rintro ⟨z,l,j,x⟩
    have same := Option.some.inj (b.symm.trans l)
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl,rfl,rfl⟩ := same
    obtain ⟨hb,v⟩ := (DeclParse.exact ..).mp j
    obtain ⟨q,g⟩ := DeclAmbiguity.classify y v
    exact ⟨rfl,rfl,q,hb,x,g⟩
  · rintro ⟨rfl,rfl,q,hb,x,g⟩
    exact ⟨_,b,(DeclParse.exact ..).mpr
      ⟨hb,(DeclAmbiguity.alternative_iff y ..).mpr ⟨q,g⟩⟩,x⟩

theorem fits_of {t : Tense.Calendar} {w : String} {r : Reading} {e : Event} {m : Count}
    (h : Possible t w r e m) : Fits r m := ((alternatives h r e m).mp h).2.2.2.2.1

/-- With a nonsingular verb the longer-base nominative cannot agree.
This removes every source of number ambiguity, including analyses
in which we do not know the noun's gender. -/
theorem nonsingular {t : Tense.Calendar} {w : String} {r u : Reading}
    {e f : Event} {m k : Count} (h : Possible t w r e m) (j : Possible t w u f k)
    (s : m ≠ .sg) : r.base = u.base ∧ r.num = u.num := by
  obtain ⟨_,rfl,_,_,x,a⟩ := (alternatives h u f k).mp j
  rcases a with ⟨b,n,_⟩|⟨_,_,_,_,p,l⟩|⟨_,_,_,_,p,l⟩
  · exact ⟨b,n⟩
  · exact (s ((x.2 p).symm.trans l)).elim
  · exact (s (((fits_of h).2 p).symm.trans l)).elim

/-- The longer spelling is a controlled formal competitor, obtained
by appending ebhy to a valid stem body. -/
def extension (r : Reading) : Reading := ⟨r.base ++ "ebhy",.masc,.nom,.sg,r.cue⟩

theorem singular {t : Tense.Calendar} {w : String} {r : Reading} {e : Event} {m : Count}
    (h : Possible t w r e m) (d : r.cas = .dat ∨ r.cas = .abl) (n : r.num = .pl) :
    Possible t w (extension r) e m ↔ m = .sg := by
  constructor
  · intro j
    exact ((fits_of j).2 rfl).symm
  · rintro rfl
    have b := ((alternatives h r e _).mp h).2.2.2.1
    exact (alternatives h ..).mpr ⟨rfl,rfl,rfl,DeclAmbiguity.extend b,
      ⟨by simp [extension],fun _ => rfl⟩,.inr (.inl ⟨rfl,d,n,rfl,rfl,rfl⟩)⟩

/-- When a reading is fixed at both ends, the word in contact
remains a sufficient observation. -/
theorem joined (w : String) (r : Reading) (e : Event) (m : Count) :
    (r,e,m) ∈ read (w ++ Sight.finite e m) ↔ r ∈ DeclParse.read w ∧ Fits r m := by
  have a := (VerbTail.read_iff (w ++ Sight.finite e m) w e m).mpr rfl
  simp only [read_iff,a,Option.some.injEq,Prod.mk.injEq,true_and,and_true,exists_eq_left']

theorem examples :
    (read "devebhyotrapaśyati").length = 5 ∧
    (read "devebhyotrapaśyataḥ").length = 4 ∧
    (read "devebhyotrapaśyanti").length = 4 ∧
    (read "devābhyāmatrapaśyanti").length = 6 ∧
    (read "mitreatrapaśyati").length = 1 ∧
    (read "mitreatrapaśyataḥ").length = 2 ∧
    read "devasyātrapaśyati" = [] ∧
    read "devotrapaśyanti" = [] := by
  decide +kernel

end Panini.Whole.DeclClause
