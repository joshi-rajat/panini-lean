import Panini.Whole.PlutaSafety

/-!
# When two pitch histories are indistinguishable after protraction

Record the prolonged position independently of pitch. For any two
finished readings of one request, equality of the sounds depends
only on this record, the earlier contours and whether the first
vowel has been lengthened.
-/

namespace Panini.Whole.Pluta
open Batch Certified Grammar.Phonemes
open B163 (Phone Stem)
open WordEndings (Nucleus Vocalic Line prolong)
open ConsonantChoice (AddressSource Protraction)

def flags (o : Line) := o.map Nucleus.pluta
def pitches (o : Line) := o.map Nucleus.tone

def melody : List Bool → List WordEndings.Tone → List WordEndings.Tone
  | b :: bs,t :: ts => (if b then WordEndings.Tone.high else t) :: melody bs ts
  | _,_ => []

theorem notes (a : List Beat) (o : Line) (ts : List WordEndings.Tone) :
    melody (flags (line a ++ o)) (a.map Beat.pitch ++ ts) =
      pitches (line a) ++ melody (flags o) ts := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    change x.pitch :: melody (flags (line a ++ o)) (a.map Beat.pitch ++ ts) = _
    rw [ih]; rfl

theorem original_tones (xs : List Beat) :
    melody (flags (line xs)) (xs.map Beat.pitch) = pitches (line xs) := by
  simpa [pitches,flags,melody] using notes xs [] []

theorem tones (xs : List Beat) (o : Line) (p : o = line xs ∨ Edit xs o) :
    pitches o = melody (flags o) (xs.map Beat.pitch) := by
  rcases p with rfl | ⟨a,x,b,rfl,_,rfl⟩
  · exact (original_tones _).symm
  · rw [List.map_append,notes]
    change pitches (line a ++ raised x :: line b) =
      pitches (line a) ++ WordEndings.Tone.high :: melody (flags (line b)) (b.map Beat.pitch)
    rw [original_tones]
    simp [pitches,raised,prolong]

def outsideLine (q : Request) :=
  match q.particle with
  | none => []
  | some p => expected p

theorem projection {q : Request} {h : Trace} {o : Output} (m : (h,o) ∈ generate q) :
    o.2.1 = outsideLine q ∧
    pitches o.2.2 = melody (flags o.2.2) (h.2.map tone) ∧
    ∃ ps, slp ps = (Address.written q.noun h.1.1.affix.num).body ∧
      o.2.2.map Nucleus.vowel = (sites ps).map (fun x => vowel x.nucleus) := by
  obtain ⟨_,_,xs,⟨ps,d,c,p⟩,k⟩ := (certified ..).mp m
  have j := (one_or_zero _ _ _ _ _ k).1
  refine ⟨?_,?_,ps,d,?_⟩
  · rcases k with ⟨u,v⟩ | ⟨r,e,g,_⟩
    · rw [outsideLine,(target_shape _ _ _ _ _ v).1]; exact u
    · rw [outsideLine,e]; exact ((particle_iff ..).mp g).2
  · rw [← p]
    apply tones
    rcases k with ⟨_,v⟩ | ⟨_,_,_,v⟩
    · exact (target_shape _ _ _ _ _ v).2.imp And.right id
    · exact .inl v
  · rw [j,← c]
    simp [line,List.map_map,Function.comp_def,note]

theorem line_eq {a b : Line} (v : a.map Nucleus.vowel = b.map Nucleus.vowel)
    (m : flags a = flags b) (t : pitches a = pitches b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => contradiction
    | cons y b =>
      obtain ⟨x,u,i⟩ := x
      obtain ⟨y,w,j⟩ := y
      obtain ⟨rfl,h⟩ := List.cons.inj v
      obtain ⟨rfl,k⟩ := List.cons.inj m
      obtain ⟨rfl,n⟩ := List.cons.inj t
      rw [ih h k n]

def Initial (bs : List Bool) := bs.head? = some true

theorem same_melody (x : Address.Input) (bs : List Bool) (n : bs ≠ [])
    (ts us : B183.Contour)
    (t : ts = Address.high x ∨ ts = B183.nighata (Address.high x))
    (u : us = Address.high x ∨ us = B183.nighata (Address.high x)) :
    melody bs (ts.map tone) = melody bs (us.map tone) ↔ ts = us ∨ Initial bs := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    rcases t with rfl|rfl <;> rcases u with rfl|rfl <;> cases b <;>
      simp [Initial,Address.pattern_iff,B183.nighata,List.replicate_succ,
        melody,tone]


theorem pitch_source {q : Request} {h : Trace} {o : Output} (m : (h,o) ∈ generate q) :
    h.2 = Address.high q.noun ∨ h.2 = B183.nighata (Address.high q.noun) := by
  rcases ((certified ..).mp m).2.1.2.2 with ⟨_,e⟩|⟨_,e⟩
  · exact .inr e
  · exact .inl e

-- connects: Panini.Whole.PlutaCall | Panini.Whole.AddressDifference | indistinguishable | A different incoming pitch is erased precisely by lengthening the first vowel, provided the lengthening patterns agree.
theorem indistinguishable {q : Request} {h k : Trace} {o u : Output}
    (m : (h,o) ∈ generate q) (n : (k,u) ∈ generate q) :
    o = u ↔ flags o.2.2 = flags u.2.2 ∧
      (h.2 = k.2 ∨ Initial (flags o.2.2)) := by
  obtain ⟨a,t,ps,e,j⟩ := projection m
  obtain ⟨b,r,ys,f,g⟩ := projection n
  have z : flags o.2.2 ≠ [] := by
    intro d
    have y := (safe _ _ _ m).2.2
    have h := congrArg List.length d
    simp [flags,y] at h
  have eq := same_melody q.noun (flags o.2.2) z h.2 k.2 (pitch_source m) (pitch_source n)
  rw [← eq]
  constructor
  · rintro rfl
    exact ⟨rfl,t.symm.trans r⟩
  · rintro ⟨c,d⟩
    obtain ⟨hh,ww⟩ := Calls.unique_word ((certified ..).mp m).2.1.1 ((certified ..).mp n).2.1.1
    change h.1.1 = k.1.1 at hh
    rw [hh] at e
    have psys := slp_injective (e.trans f.symm)
    rw [psys] at j
    rw [c] at t d
    exact Prod.ext ww (Prod.ext (a.trans b.symm) (line_eq (j.trans g.symm) c
      (t.trans (d.trans r.symm))))

end Panini.Whole.Pluta
