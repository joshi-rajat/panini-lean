import Panini.Whole.PlutaChoices
import Panini.Whole.AddressDifference

/-!
# Assign a sentence contour to the actual phones

Every vowel takes exactly one pitch. Failure includes excess tones
as well as missing ones. The in-situ right context will determine
the consonant gap used in assessing each candidate for protraction.
-/

namespace Panini.Whole.Pluta
open Batch Certified Grammar.Phonemes
open B163 (Phone Stem)
open WordEndings (Nucleus Vocalic Line prolong)
open ConsonantChoice (AddressSource Protraction)

def tone : B183.Tone → WordEndings.Tone
  | .udatta => .high | .anudatta => .low | .svarita => .svarita

def sites : Stem → List Site
  | [] => []
  | p :: ps => match asVowel? p with
    | some v => ⟨v,ps⟩ :: sites ps
    | none => sites ps

theorem at_site (x : Site) (ps : Stem) :
    x ∈ sites ps ↔ ∃ a, ps = a ++ ofVowel x.nucleus :: x.following := by
  induction ps with
  | nil => simp [sites]
  | cons p ps ih =>
    have inv (v : B127.V) (e : asVowel? p = some v) : p = ofVowel v := by
      have h := asVowel_exact p
      rw [e] at h
      split at h
      · exact (Option.some.inj h).symm
      · contradiction
    constructor
    · intro h
      rw [sites] at h
      have k (u : x ∈ sites ps) : ∃ a, p :: ps = a ++ ofVowel x.nucleus :: x.following := by
        obtain ⟨a,g⟩ := ih.mp u
        exact ⟨p :: a,congrArg (p :: ·) g⟩
      split at h
      · rename_i v e
        rcases List.mem_cons.mp h with rfl|m
        · exact ⟨[],congrArg (· :: ps) (inv v e)⟩
        · exact k m
      · exact k h
    · rintro ⟨a,h⟩
      cases a with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj h
        rw [sites,(vowel_text _).1]
        exact List.mem_cons_self
      | cons q a =>
        obtain ⟨_,d⟩ := List.cons.inj h
        have g := ih.mpr ⟨a,d⟩
        rw [sites]
        split <;> simp [g]

theorem agrees (p : Phone) :
    B132.isVowel (Integration.Strong.slp p) = (asVowel? p).isSome := by
  cases p with
  | listed x => cases x <;> decide
  | _ => decide

theorem vowels (ps : Stem) : (sites ps).length = B132.nuclei (slp ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (sites (p :: ps)).length =
      ((Integration.Strong.slp p :: (slp ps).data).filter B132.isVowel).length
    rw [sites,List.filter_cons,agrees]
    cases asVowel? p <;> simp [ih,B132.nuclei]

def assign : List Site → B183.Contour → Option (List Beat)
  | [],[] => some []
  | x :: xs,p :: ps => (assign xs ps).map (⟨x,tone p⟩ :: ·)
  | _,_ => none

def Aligned (ps : Stem) (ts : B183.Contour) (xs : List Beat) :=
  xs.map Beat.site = sites ps ∧ xs.map Beat.pitch = ts.map tone

theorem assign_iff (ys : List Site) (ts : B183.Contour) (xs : List Beat) :
    assign ys ts = some xs ↔ xs.map Beat.site = ys ∧ xs.map Beat.pitch = ts.map tone := by
  induction ys generalizing ts xs with
  | nil => cases ts <;> cases xs <;> simp [assign]
  | cons y ys ih =>
    cases ts with
    | nil => cases xs <;> simp [assign]
    | cons p ts =>
      cases xs with
      | nil => simp [assign]
      | cons x xs =>
        obtain ⟨u,t⟩ := x
        simp [assign,Option.map_eq_some',ih,eq_comm,and_assoc,and_left_comm,and_comm]

theorem assigned (ys : List Site) (ts : B183.Contour) :
    (∃ xs, assign ys ts = some xs) ↔ ys.length = ts.length := by
  induction ys generalizing ts with
  | nil => cases ts <;> simp [assign]
  | cons y ys ih =>
    cases ts with
    | nil => simp [assign]
    | cons t ts =>
      simp only [assign,List.length_cons,Nat.succ.injEq,← ih ts]
      cases assign ys ts <;> simp


def spoken (x : Address.Input) (h : Address.History) : Option Stem :=
  readSLP? (Address.written x h.affix.num).body

def parse (x : Address.Input) (h : Address.History) (ts : B183.Contour) :=
  (spoken x h).bind fun ps => assign (sites ps) ts

def Scan (x : Address.Input) (h : Address.History) (ts : B183.Contour) (xs : List Beat) :=
  ∃ ps, slp ps = (Address.written x h.affix.num).body ∧ Aligned ps ts xs

theorem parse_iff (x : Address.Input) (h : Address.History) (ts : B183.Contour)
    (xs : List Beat) :
    parse x h ts = some xs ↔ Scan x h ts xs := by
  simp [parse,spoken,Option.bind_eq_some,readSLP_iff,assign_iff,Scan,Aligned]

theorem last_count (x : Address.Input) (n : B063.Count) :
    B132.nuclei (Address.written x n).body = B132.nuclei x.code + 1 := by
  change B132.nuclei (x.code ++ (Address.last n).body) = _
  have u (a b : String) : B132.nuclei (a ++ b) = B132.nuclei a + B132.nuclei b := by
    simp [B132.nuclei,List.filter_append,String.data_append]
  rw [u,(Address.last_iff n).2.2]

theorem length_of_accent {s : Calls.Scene} {r : Calls.Record} {w : String} {ts : B183.Contour}
    (g : Calls.Allows s r (w,ts)) :
    ts.length = B132.nuclei s.noun.code + 1 := by
  rcases g.2.2 with ⟨_,e⟩|⟨_,e⟩ <;>
    change ts = _ at e <;> simp [e,Address.pattern_iff,B183.nighata]

theorem parsed {s : Calls.Scene} {r : Calls.Record} {w : String} {ts : B183.Contour}
    (g : Calls.Allows s r (w,ts)) :
    ∃ xs, parse s.noun r.1 ts = some xs ∧ xs ≠ [] := by
  have q := Address.writes ((Address.complete ..).mpr g.1)
  obtain ⟨ps,d⟩ : ∃ ps, spoken s.noun r.1 = some ps := by
    unfold Citation.Form.read Grammar.Phonemes.slpToIAST? at q
    unfold spoken
    cases h : readSLP? (Address.written s.noun r.1.affix.num).body with
    | none => simp [h] at q
    | some ys => exact ⟨ys,rfl⟩
  have m := (readSLP_iff ..).mp d
  have k : (sites ps).length = ts.length := by
    rw [vowels,m,last_count,length_of_accent g]
  obtain ⟨xs,f⟩ := (assigned ..).mpr k
  refine ⟨xs,by rw [parse,d]; exact f,?_⟩
  intro e
  have b := (assign_iff ..).mp f
  rw [← b.1,e,length_of_accent g] at k
  simp at k

end Panini.Whole.Pluta
