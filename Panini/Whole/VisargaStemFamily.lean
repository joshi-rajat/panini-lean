import Panini.Whole.VisargaStemInverse

/-!
# One interface for the enlarged class and the six alternating stems
-/

namespace Panini.Whole.VisargaStem
open Batch Integration
open Nouns (Entry Request History)
open B063 (Case Count)

def Available : Entry → Prop
  | .ordinary stem _ => ∃ b, Base stem b
  | .alternating _ => True

def Legal (x : Request) (t : History) (w : String) :=
  match x.entry,t with
  | .ordinary stem g,.inl h =>
    let a : Nominal.Request := ⟨stem,g,x.cas,x.count⟩
    Attachment a h.1 h.2.1 ∧ Nominal.Resolved h.2.1 h.2.2.1 h.2.2.2.1 ∧
      Nominal.Finished h.2.2.2.1 h.2.2.2.2 w
  | .ordinary _ _,.inr _ => False
  | .alternating _,_ => Nouns.Legal x t w

def run (s : Bool) (x : Request) : List (History × String) :=
  match x.entry with
  | .ordinary stem g =>
    ((grammar s).run ⟨stem,g,x.cas,x.count⟩).map fun (h,w) => (.inl h,w)
  | .alternating _ => Nouns.run s x

theorem exact (s : Bool) (x : Request) (h : History) (w : String) :
    (h,w) ∈ run s x ↔ Legal x h w := by
  rcases x with ⟨_ | _,c,k⟩
  · cases h <;> simp [run,Legal,List.mem_map,Prod.exists,Pass.checked]
    rfl
  · rename_i r
    exact Nouns.exact s ⟨.alternating r,c,k⟩ h w

def inflect (s : Bool) : Pass Request History String where
  accepts x := Available x.entry ∧ 0 < x.count
  allows := Legal
  run := run s
  checked := exact s
  progress x := by
    rcases x with ⟨e,c,k⟩
    cases e with
    | alternating r => exact (Nouns.inflect s).progress ⟨.alternating r,c,k⟩
    | ordinary a g =>
      have h := (grammar s).progress ⟨a,g,c,k⟩
      constructor
      · intro t
        obtain ⟨f,w,m⟩ := h.mp t
        exact ⟨.inl f,w,m⟩
      · rintro ⟨f,w,m⟩
        cases f with
        | inl f => exact h.mpr ⟨f,w,m⟩
        | inr => contradiction

def analyze (e : Entry) (w : String) :=
  match e with
  | .ordinary a g => parse a g w
  | .alternating _ => Nouns.analyze e w

theorem reverse (s : Bool) (x : Request) (w : String) :
    w ∈ (inflect s).outputs x ↔ ∃ n, Nominal.Numbered x.count n ∧
      (x.cas,n) ∈ analyze x.entry w := by
  rcases x with ⟨e,c,k⟩
  cases e with
  | ordinary a g =>
    simpa only [Pass.outputs,inflect,run,List.map_map,Function.comp_def,analyze]
      using inverse s ⟨a,g,c,k⟩ w
  | alternating r => exact Nouns.reverse s ⟨.alternating r,c,k⟩ w

theorem agrees (s : Bool) (x : Request) (h : 'ḥ' ∉ x.entry.stem.data) :
    (inflect s).run x = (Nouns.inflect s).run x := by
  rcases x with ⟨e,c,k⟩
  cases e with
  | ordinary a g =>
    simp only [inflect,run,Nouns.inflect,Nouns.run,histories s ⟨a,g,c,k⟩ h]
  | alternating _ => rfl

theorem issued (x : Request) (t : History) (w : String) (n : Count)
    (p : Nominal.Numbered x.count n) (l : Legal x t w) :
    Nouns.citation t = B063.sup x.cas n := by
  rcases x with ⟨e,c,k⟩
  cases e with
  | alternating r => exact Nouns.issued ⟨.alternating r,c,k⟩ t w n p l
  | ordinary a g =>
    cases t with
    | inr => contradiction
    | inl u =>
      obtain ⟨_,m,_,hm,_,e⟩ := l.1
      obtain rfl := Construction.number_unique p hm
      rw [Nouns.citation,e]
      rfl

end Panini.Whole.VisargaStem
