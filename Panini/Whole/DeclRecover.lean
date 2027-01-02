import Panini.Whole.DeclBorder
import Panini.Whole.DeclSpans

/-!
# Can one recover the headwords, cuts and numbers together?

The finite border test is applied at each cut, including the first.
The test uses evidence about the remaining text which a successful
analysis must supply. Merely checking that the headwords have
different spellings would not justify this conclusion.
-/

namespace Panini.Whole.DeclRecover
open Batch Certified
open DeclChunk (Tag)
open DeclSpans (Line Fits tags read masculine unfold_one)
open DeclLexicon (Plan entries)
open DeclBorder (Next Label)
open B063 (Count)

variable {u : String} {m : Count} {xs ys : Line} {first : Bool}

theorem next (a : Fits m false u xs) : Next u.data := by
  cases xs with
  | nil =>
    have e : u = "" := a
    exact .inl (by rw [e])
  | cons x xs =>
    obtain ⟨z,s⟩ := x
    obtain ⟨g,b,r,rfl,_⟩ := a
    rw [String.data_append]
    exact DeclBorder.medial ⟨g,unfold_one b⟩

theorem step {z y : Tag} {s t r v : String}
    (a : Label first z s) (b : Label first y t)
    (h : z.body ++ s ++ r = y.body ++ t ++ v)
    (ar : Fits m false r xs) (bv : Fits m false v ys) :
    z.body = y.body ∧ s = t ∧ z.num = y.num ∧ r = v := by
  have e := congrArg String.data h
  rw [String.data_append,String.data_append (y.body ++ t)] at e
  obtain ⟨l,k,g,r⟩ := DeclBorder.split a b e (next ar) (next bv)
  exact ⟨l,k,g,String.ext r⟩

/-- The suffix string fixes the width of contact even where multiple
roles remain possible. The bodies and numbers fix all other fields. -/
theorem unique (a : Fits m first u xs) (b : Fits m first u ys) :
    entries first (tags xs) = entries first (tags ys) ∧
    (tags xs).map Tag.num = (tags ys).map Tag.num ∧
    xs.map Prod.snd = ys.map Prod.snd := by
  have nil {f : Bool} {r : String} {z : Tag} {s : String} {zs : Line}
      (e : Fits m f r ((z,s) :: zs)) : r ≠ "" :=
    (DeclSpans.populated e).mp (by simp [tags])
  induction xs generalizing ys u first with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons y ys => obtain ⟨z,s⟩ := y; exact (nil b a).elim
  | cons x xs ih =>
    obtain ⟨z,s⟩ := x
    cases ys with
    | nil => exact (nil a b).elim
    | cons y ys =>
      obtain ⟨y,t⟩ := y
      obtain ⟨az,hz,r,rfl,g⟩ := a
      obtain ⟨ay,hy,v,e,l⟩ := b
      obtain ⟨body,rfl,num,rfl⟩ := step (first := first)
        ⟨az,unfold_one hz⟩ ⟨ay,unfold_one hy⟩ e g l
      obtain ⟨j,k,h⟩ := ih g l
      have entry : DeclLexicon.entry first z = DeclLexicon.entry first y := by
        simp [DeclLexicon.entry,DeclLine.base,Tag.item,body,masculine az,masculine ay]
      simp only [tags] at j k
      simp only [tags,List.map_cons,entries,j,k,h,num,entry,and_self]

/-- The lexical observation is independent of which role restrictions
are imposed, provided each side actually has a reading. -/
theorem observation {p p' : Plan} {w : String} {r r' : DeclListen.Reading}
    (a : r ∈ read p w) (b : r' ∈ read p' w) :
    entries true r.1 = entries true r'.1 ∧ r.1.map Tag.num = r'.1.map Tag.num ∧
      r.2 = r'.2 := by
  obtain ⟨zs,q,e,n⟩ := r
  obtain ⟨zs',q',e',n'⟩ := r'
  obtain ⟨_,_,xs,k,_,h,rfl⟩ := (DeclSpans.read_iff ..).mp a
  obtain ⟨_,_,ys,l,_,g,rfl⟩ := (DeclSpans.read_iff ..).mp b
  cases Option.some.inj (k.symm.trans l)
  have t := unique h g
  exact ⟨t.1,t.2.1,rfl⟩

open DeclProgram (Input)
open DeclLexicon (nouns)
open DeclOrigins (book)

def numbers (xs : List DeclLine.Item) :=
  xs.map fun x => Integration.NumberCase.number? x.focus.count

theorem columns {zs : List Tag} {is : List DeclLine.Item} (h : DeclRepresent.Matches zs is) :
    numbers is = (zs.map Tag.num).map some := by
  induction zs generalizing is with
  | nil => cases is <;> simp_all [DeclRepresent.Matches,numbers]
  | cons z zs ih =>
    cases is with
    | nil => exact False.elim h
    | cons x xs =>
      obtain ⟨⟨_,_,_,n⟩,d⟩ := h
      exact congrArg (some z.num :: ·) (ih d) |>
        Eq.trans (congrArg (· :: numbers xs) ((Nominal.column ..).mpr n))

theorem recover {p : Plan} {y : Input} {order : List Nat} {w : String} {b : Bool}
    (h : w ∈ DeclProgram.run (book b) p y order) :
    ∃ r ∈ read p w, nouns true y.items = entries true r.1 ∧
      numbers y.items = (r.1.map Tag.num).map some ∧
      y.adverb.cue = r.2.1 ∧ y.event = r.2.2.1 ∧
      Integration.NumberCase.number? y.frame.actor.count = some r.2.2.2 := by
  have eq : book b = book false := by rw [DeclOrigins.vocabulary,DeclOrigins.vocabulary]
  rw [eq] at h
  obtain ⟨_,⟨v,d⟩,a⟩ := (DeclProgram.output ..).mp h
  obtain ⟨_,_,_,zs,n,c,k,t⟩ := (DeclReplay.exact ..).mp a
  obtain ⟨l,r⟩ := DeclLexicon.recover c true
  exact ⟨(zs,y.adverb.cue,y.event,n),
    List.mem_filter.mpr ⟨t,(DeclLexicon.allows ..).mpr (by rw [l,r]; exact ⟨v,d⟩)⟩,
    l.symm,columns c,rfl,rfl,(Nominal.column ..).mpr k⟩

/-- The two underlying analyses are compared without fixing their lengths,
participant identities, contact order, evidence or overt role test.
Equality of the finished text forces all the fields below. -/
-- connects: Panini.Whole.DeclBorder | Panini.Whole.DeclReplay | determine | Two complete events with the same joined text have the same sequence of headwords and numbers even if their roles differ.
theorem determine {p p' : Plan} {y y' : Input} {o o' : List Nat} {w : String} {b b' : Bool}
    (h : w ∈ DeclProgram.run (book b) p y o)
    (j : w ∈ DeclProgram.run (book b') p' y' o') :
    nouns true y.items = nouns true y'.items ∧ numbers y.items = numbers y'.items ∧
      y.adverb.cue = y'.adverb.cue ∧ y.event = y'.event ∧
      Integration.NumberCase.number? y.frame.actor.count =
        Integration.NumberCase.number? y'.frame.actor.count := by
  obtain ⟨_,a,k,n,c,e,v⟩ := recover h
  obtain ⟨_,a',k',n',c',e',v'⟩ := recover j
  obtain ⟨l,g,d⟩ := observation a a'
  simp only [k,k',l,n,n',g,c,c',e,e',v,v',d,and_self]

end Panini.Whole.DeclRecover
