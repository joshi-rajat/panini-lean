import Panini.Whole.ManyeSite

namespace Panini.Whole.Manye
open Batch Grammar Certified SentenceAccent
open B183 (Contour Tone nighata)
open Repetition.Finite (TeaseSpec)

/-!
# The utterance with one marked joking or serious reading

A joking use protects the future. In a serious use the construction
itself supplies no protection, but other independent protections
are still checked. Inputs give the intrinsic pitch of the surface
future, with one entry for each of its vowels.
-/

def fits (p : PairWords) (u : Contour) :=
  u.length = (B133.nuclei p.future.data).length

def vowelCount (j : Bool) := if j then 3 else 2

theorem counts (j : Bool) :
    (B133.nuclei (table j).future.data).length = vowelCount j := by cases j <;> rfl

def Ready (i : Input) :=
  Valid i.analysis ∧ i.context.vedic = false ∧ InScope i ∧
  i.pitch.length = vowelCount i.analysis.joking

structure History where
  action : Agreement.Ending
  attendant : Agreement.Ending
  retain : Bool

abbrev Form := PairWords × Contour

def Competitors (i : Input) (a b : Agreement.Ending) (p : PairWords) (v : Bool) :=
  (i.analysis.joking = true ∧ v = true) ∨
  (i.analysis.joking = false ∧
    Tin.Derives (expression i a b p) v (Tin.pitch i.pitch v))

def choose (i : Input) (a b : Agreement.Ending) (p : PairWords) :=
  if i.analysis.joking then [true] else (Tin.generate (expression i a b p)).map Prod.fst

theorem decisions (i : Input) (a b : Agreement.Ending) (p : PairWords) (v : Bool) :
    v ∈ choose i a b p ↔ Competitors i a b p v := by
  unfold choose Competitors
  cases h : i.analysis.joking
  · simp only [Bool.false_eq_true,if_false,false_and,false_or,true_and,List.mem_map,Prod.exists,
      Tin.certified]
    constructor
    · rintro ⟨_,q,k,rfl⟩
      have d : q = Tin.pitch i.pitch _ := k.2.1
      rwa [d] at k
    · exact fun k => ⟨v,_,k,rfl⟩
  · simp

def Derives (i : Input) (h : History) (o : Form) :=
  Valid i.analysis ∧ i.context.vedic = false ∧
  Agreement.Permitted (pair i.analysis) h.action h.attendant ∧
  Wording h.action h.attendant o.1 ∧ fits o.1 i.pitch ∧
  (∃ u, TeaseSpec (query i h.action h.attendant o.1 u)) ∧
  Competitors i h.action h.attendant o.1 h.retain ∧ o.2 = Tin.pitch i.pitch h.retain

def offer (i : Input) (a b : Agreement.Ending) (p : PairWords) : List (History × Form) :=
  if checkPitch i a b p && i.pitch.length == (B133.nuclei p.future.data).length then
    (choose i a b p).map fun v => (⟨a,b,v⟩,(p,Tin.pitch i.pitch v))
  else []

def generate (i : Input) : List (History × Form) :=
  let k := Agreement.pair (pair i.analysis)
  if check i.analysis && !i.context.vedic then
    (spelling k.1 k.2).toList.flatMap (offer i k.1 k.2)
  else []

theorem offered (i : Input) (a b : Agreement.Ending) (p : PairWords) (h : History) (o : Form) :
    (h,o) ∈ offer i a b p ↔
    h.action = a ∧ h.attendant = b ∧ o.1 = p ∧ fits p i.pitch ∧
    (∃ u, TeaseSpec (query i a b p u)) ∧
    Competitors i a b p h.retain ∧ o.2 = Tin.pitch i.pitch h.retain := by
  have t : (∃ u, TeaseSpec (query i a b p u)) ↔ checkPitch i a b p = true := by
    simp [tone,test,← exists_and_left]
  rw [t,offer]
  split
  · rename_i k
    obtain ⟨j,f⟩ := (Bool.and_eq_true ..).mp k
    have e : fits p i.pitch := beq_iff_eq.mp f
    obtain ⟨x,y,v⟩ := h
    obtain ⟨w,s⟩ := o
    simp only [j,e,true_and,List.mem_map,decisions,Prod.mk.injEq,History.mk.injEq]
    constructor
    · rintro ⟨_,u,⟨rfl,rfl,rfl⟩,rfl,rfl⟩
      exact ⟨rfl,rfl,rfl,u,rfl⟩
    · rintro ⟨rfl,rfl,rfl,u,rfl⟩
      exact ⟨_,u,⟨rfl,rfl,rfl⟩,rfl,rfl⟩
  · rename_i k
    simp only [List.not_mem_nil,false_iff]
    rintro ⟨_,_,_,e,j,_⟩
    exact k ((Bool.and_eq_true ..).mpr ⟨j,beq_iff_eq.mpr e⟩)


theorem exact (i : Input) (h : History) (o : Form) :
    (h,o) ∈ generate i ↔ Derives i h o := by
  simp only [generate]
  split
  · rename_i k
    have ⟨v,j⟩ := (Bool.and_eq_true ..).mp k
    have a := (ready _).mp v
    have b := Bool.not_eq_true' .. |>.mp j
    rw [List.mem_flatMap,Derives,and_iff_right a,and_iff_right b,← Agreement.pair_iff]
    simp only [Option.mem_toList,Option.mem_def,spells,offered]
    generalize Agreement.pair (pair i.analysis) = x
    obtain ⟨l,r⟩ := x
    obtain ⟨p,q,m⟩ := h
    obtain ⟨z,c⟩ := o
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨_,u,rfl,rfl,rfl,d,t,e,f⟩
      exact ⟨⟨rfl,rfl⟩,u,d,t,e,f⟩
    · rintro ⟨⟨rfl,rfl⟩,u,d,t,e,f⟩
      exact ⟨_,u,rfl,rfl,rfl,d,t,e,f⟩
  · rename_i k
    simp only [List.not_mem_nil,false_iff]
    rintro ⟨a,b,_⟩
    exact k (by simp [ready,a,b])

theorem origin {i : Input} {h : History} {o : Form} (d : Derives i h o) :
    Ready i ∧ o.1 = table i.analysis.joking := by
  obtain ⟨v,a,e,l,f,⟨u,r⟩,_⟩ := d
  have b := (result v e _).mp l
  rw [fits,b,counts] at f
  exact ⟨⟨v,a,((tone ..).mp r).1,f⟩,b⟩

theorem proceeds (i : Input) (a b : Agreement.Ending) (p : PairWords) :
    ∃ v, Competitors i a b p v := by
  cases m : i.analysis.joking with
  | false =>
    obtain ⟨v,u,h⟩ := (Tin.progress (expression i a b p)).mp ⟨rfl,rfl⟩
    have e : u = Tin.pitch i.pitch v := h.2.1
    exact ⟨v,.inr ⟨m,e ▸ h⟩⟩
  | true => exact ⟨true,.inl ⟨m,rfl⟩⟩

theorem progress (i : Input) : Ready i ↔ ∃ h o, Derives i h o := by
  constructor
  · rintro ⟨a,b,c,f⟩
    let p := table i.analysis.joking
    let t := forms i.analysis.joking
    have k := (licensed a t.1 t.2).mpr rfl
    obtain ⟨v,u⟩ := proceeds i t.1 t.2 p
    exact ⟨⟨t.1,t.2,v⟩,(p,Tin.pitch i.pitch v),a,b,k,(result a k p).mpr rfl,
      f.trans (counts _).symm,⟨_,(tone ..).mpr ⟨c,names _,rfl⟩⟩,u,rfl⟩
  · rintro ⟨_,_,d⟩
    exact (origin d).1

def grammar : Pass Input History Form where
  accepts := Ready
  allows := Derives
  run := generate
  checked := exact
  progress := progress

end Panini.Whole.Manye
