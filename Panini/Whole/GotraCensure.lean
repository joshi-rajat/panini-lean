import Panini.Whole.GotraSound

namespace Panini.Whole.AfterVerb
open Batch Certified SentenceAccent
open B183 (Contour Tone nighata)
open VerbalGroup (Pitches)

/-!
# Censure in both directions

Fix direct censure of a nonplural action, with no independent
praise lowering. Compare different noun keys with the same
incoming pitches, in a position eligible for the 57 protection.
-/

def Censures (i : Input) :=
  Valid i ∧ visible i ∧ ¬ praises i ∧
  i.verb.external.opening = .internal ∧ i.noun.opening = .internal ∧
  i.verb.blame.focus = .act ∧ i.verb.blame.plural = false ∧
  i.noun.link = .direct ∧ i.noun.sense = .censure

def lowered (i : Input) : Pitches :=
  ⟨[],nighata i.verb.stem,nighata i.verb.ending⟩

theorem other {i : Input} (h : Censures i) (d : ¬ Gotra (word i.noun)) :
    censure i := by
  obtain ⟨v,_,_,a,_,f,_,l,s⟩ := h
  exact (only_other i).mpr ⟨v.2.1,a,f,l,s,d⟩

theorem forced {i : Input} (h : Censures i) (d : ¬ Gotra (word i.noun))
    {p : Pitches} (v : p ∈ VerbalGroup.attachedWord.outputs (place i)) :
    p = lowered i := by
  have u := other h d
  have k := excludes_prefix h.2.1
  have y : i.verb.blame.plural = false := h.2.2.2.2.2.2.1
  obtain ⟨⟨b,c⟩,a⟩ := (VerbalGroup.attachedWord.realizes ..).mp v
  obtain ⟨_,s,e⟩ := (VerbalGroup.factor (context i) b c p).mp a.2
  cases c
  · rw [e,VerbalGroup.erase]
    simp [lowered,VerbalGroup.low,context,VerbalGroup.input,place,k]
  · exact Bool.noConfusion ((show i.verb.blame.plural = true from s.2 u).symm.trans y)


theorem reverse (i : Input) (h : Censures i) (d : ¬ Gotra (word i.noun))
    (p : Pitches) (q : Contour) :
    (p,q) ∈ grammar.outputs i ↔ p = lowered i ∧ q = i.noun.pitch := by
  rw [outputs]
  have e : licensed (finiteWord i) i.noun q ↔ q = i.noun.pitch := by
    have k := (incompatible i (other h d)).1
    rw [← spelling,choices,if_neg (by simp [k])]
    simp [Tin.pitch,eq_comm]
  rw [e]
  constructor
  · rintro ⟨v,t⟩
    exact ⟨forced h d v,t⟩
  · rintro ⟨rfl,t⟩
    obtain ⟨bs,r,u⟩ := (progress i).mp h.1
    have j : r.1 ∈ VerbalGroup.attachedWord.outputs (place i) :=
      (VerbalGroup.attachedWord.realizes ..).mpr ⟨bs.1,u.1⟩
    exact ⟨(forced h d j) ▸ j,t⟩

theorem forward (i : Input) (h : Censures i) (d : Gotra (word i.noun))
    (p : Pitches) (q : Contour) :
    (p,q) ∈ grammar.outputs i ↔ p = unchanged i ∧
      (q = nighata i.noun.pitch ∨ (i.noun.key = "nāma" ∧ q = i.noun.pitch)) := by
  have e := (reciprocal i).mpr ⟨h.2.1,d⟩
  rw [prediction i h.1 e h.2.2.1,NounPitch,if_pos h.2.2.2.2.1]

def Comparable (i j : Input) :=
  Censures i ∧ Censures j ∧ Gotra (word i.noun) ∧ ¬ Gotra (word j.noun) ∧
  i.verb.stem = j.verb.stem ∧ i.verb.ending = j.verb.ending ∧
  i.noun.pitch = j.noun.pitch

def Flat (p : Contour) := ∀ t ∈ p, t = Tone.anudatta
theorem recognition {i j : Input} (h : Comparable i j) :
    (∃ o, o ∈ grammar.outputs i ∧ o ∈ grammar.outputs j) ↔
    Flat i.verb.stem ∧ Flat i.verb.ending ∧ (Flat i.noun.pitch ∨ i.noun.key = "nāma") := by
  obtain ⟨a,b,c,d,x,y,z⟩ := h
  simp only [Prod.exists,forward i a c,reverse j b d,unchanged,lowered,← x,← y,← z,
    Flat,← Tin.flat]
  constructor
  · rintro ⟨p,q,⟨e,k⟩,rfl,rfl⟩
    obtain ⟨_,l,m⟩ := Pitches.mk.inj e
    exact ⟨l.symm,m.symm,k.imp_right And.left⟩
  · rintro ⟨u,v,t⟩
    refine ⟨_,_,⟨?_,?_⟩,rfl,rfl⟩
    · rw [← u,← v]
    · exact t.imp_right fun e => ⟨e,rfl⟩


/-- The special nāma option can mask the contrast in a single
observation. Equality of both languages still needs all vowels low. -/
theorem languages {i j : Input} (h : Comparable i j) :
    (∀ o, o ∈ grammar.outputs i ↔ o ∈ grammar.outputs j) ↔
    Flat i.verb.stem ∧ Flat i.verb.ending ∧ Flat i.noun.pitch := by
  obtain ⟨a,b,c,d,x,y,z⟩ := h
  simp only [Prod.forall,forward i a c,reverse j b d,unchanged,lowered,← x,← y,← z,
    Flat,← Tin.flat]
  constructor
  · intro k
    obtain ⟨e,v⟩ := (k _ _).mp ⟨rfl,.inl rfl⟩
    obtain ⟨_,l,m⟩ := Pitches.mk.inj e
    exact ⟨l,m,v.symm⟩
  · rintro ⟨p,q,r⟩ u v
    rw [← p,← q,← r]
    exact and_congr_right fun _ => ⟨fun t => t.elim id And.right,Or.inl⟩

end Panini.Whole.AfterVerb
