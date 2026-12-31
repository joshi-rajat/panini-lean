import Panini.Whole.GotraScope
import Panini.Whole.GroupContrast

namespace Panini.Whole.AfterVerb
open Batch Certified SentenceAccent
open B183 (Contour Tone nighata)
open VerbalGroup (Pitches)

/-- The group will have no prefixes and preserve the entire incoming
track in this configuration. -/
def unchanged (i : Input) : Pitches := ⟨[],i.verb.stem,i.verb.ending⟩

theorem incoming (i : Input) (a : protects i = true) :
    VerbalGroup.give (context i) true true = unchanged i := by
  have k := excludes_prefix ((reciprocal i).mp a).1
  rw [VerbalGroup.preserve]
  simp [VerbalGroup.finish,VerbalGroup.incoming,context,VerbalGroup.input,place,
    k,Tin.pitch,VerbalGroup.cascade,unchanged]

theorem determined (i : Input) (h : Valid i) (a : protects i = true) (b : ¬ praises i)
    (p : Pitches) : p ∈ VerbalGroup.attachedWord.outputs (place i) ↔ p = unchanged i := by
  have e {q : Pitches} (j : q ∈ VerbalGroup.attachedWord.outputs (place i)) :
      q = unchanged i := by
    obtain ⟨bs,d⟩ := (VerbalGroup.attachedWord.realizes ..).mp j
    have v : VerbalGroup.Derives (context i) bs q := d.2
    obtain rfl := fixed a b v
    exact (VerbalGroup.result v).trans (incoming i a)
  refine ⟨e,?_⟩
  intro y
  obtain ⟨bs,r,t⟩ := (progress i).mp h
  have j : r.1 ∈ VerbalGroup.attachedWord.outputs (place i) :=
    (VerbalGroup.attachedWord.realizes ..).mpr ⟨bs.1,t.1⟩
  rw [y,← e j]
  exact j


def NounPitch (i : Input) (q : Contour) :=
  if i.noun.opening = .internal then
    q = nighata i.noun.pitch ∨ (i.noun.key = "nāma" ∧ q = i.noun.pitch)
  else q = i.noun.pitch

theorem prediction (i : Input) (h : Valid i) (a : protects i = true) (b : ¬ praises i)
    (p : Pitches) (q : Contour) :
    (p,q) ∈ grammar.outputs i ↔ p = unchanged i ∧ NounPitch i q := by
  rw [outputs,determined i h a b]
  have u := ((reciprocal i).mp a).2
  have v : (finiteWord i).kind = .tin := h.2.1
  have e : AfterTin (frame (finiteWord i) i.noun) ↔ i.noun.opening = .internal := by
    simp [AfterTin,frame,u,v]
  have l : Low ⟨frame (finiteWord i) i.noun,i.noun.pitch,q⟩ ↔ q = nighata i.noun.pitch := by
    simp [Low,nighata,List.eq_replicate_iff]
  simp only [licensed,Nominal,e,l,Keeps,Due,v,u,true_and,and_true,NounPitch]
  by_cases d : i.noun.opening = .internal <;> simp [d,frame,word]

def Two (i : Input) :=
  ∃ x ∈ grammar.outputs i, ∃ y ∈ grammar.outputs i, x ≠ y

theorem two_iff (i : Input) (h : Valid i) (a : protects i = true) (b : ¬ praises i) :
    Two i ↔ i.noun.opening = .internal ∧ i.noun.key = "nāma" ∧
      ∃ t ∈ i.noun.pitch, t ≠ .anudatta := by
  have r : (∃ t ∈ i.noun.pitch, t ≠ .anudatta) ↔ i.noun.pitch ≠ nighata i.noun.pitch := by
    simp [nighata,List.eq_replicate_iff]
  rw [r]
  constructor
  · rintro ⟨⟨x,p⟩,j,⟨y,q⟩,k,m⟩
    obtain ⟨rfl,u⟩ := (prediction i h a b ..).mp j
    obtain ⟨rfl,v⟩ := (prediction i h a b ..).mp k
    by_cases d : i.noun.opening = .internal
    · simp only [NounPitch,if_pos d] at u v
      rcases u with rfl|⟨n,rfl⟩ <;> rcases v with rfl|⟨f,rfl⟩
      · contradiction
      · exact ⟨d,f,fun e => m (by rw [← e])⟩
      · exact ⟨d,n,fun e => m (by rw [← e])⟩
      · contradiction
    · simp only [NounPitch,if_neg d] at u v
      exact (m (by rw [u,v])).elim
  · rintro ⟨d,n,e⟩
    refine ⟨(unchanged i,i.noun.pitch),(prediction i h a b ..).mpr ⟨rfl,?_⟩,
      (unchanged i,nighata i.noun.pitch),(prediction i h a b ..).mpr ⟨rfl,?_⟩,
      fun u => e (Prod.mk.inj u).2⟩ <;> simp [NounPitch,d,n]

end Panini.Whole.AfterVerb
