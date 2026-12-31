import Panini.Whole.HiReading

namespace Panini.Whole.CausalHi
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour Tone nighata)

/-!
# Build the index once for repeated queries

Skip an occurrence search if the entire frame lacks the trigger.
A test for mandatory protection can stop at its first witness.
-/

def pretest (g : Tin.Ground) (f : Frame) :=
  Tin.enabled g (if g = .silentKim then f else Tin.earlier f)

theorem guard (g : Tin.Ground) (f : Frame) (h : Tin.wins g f = true) :
    pretest g f = true := by
  rw [pretest,Tin.active _ _ []]
  apply (Tin.exhaustive g f []).mpr
  obtain ⟨x,a,b,_⟩ := (Tin.winner g f []).mp h
  exact ⟨x,a,b⟩

def quick (c : Tin.Analysis) (f : Frame) (r : Tin.Cause) :=
  match r with
  | .prior g => pretest g f && Tin.wins g f
  | _ => Tin.fired c f r

theorem quicker (c : Tin.Analysis) (f : Frame) (r : Tin.Cause) :
    quick c f r = Tin.fired c f r := by
  cases r with
  | prior g =>
    cases h : Tin.wins g f
    · simp [quick,Tin.fired,h]
    · simp [quick,Tin.fired,h,guard _ _ h]
  | _ => rfl

def fixedTone (c : Tin.Analysis) (f : Frame) :=
  (Tin.agenda f).any fun r => Tin.treatment r == .retain && quick c f r

theorem fixed_iff (c : Tin.Analysis) (f : Frame) (p : Contour) :
    fixedTone c f = true ↔ Tin.Required c f p := by
  rw [← Tin.requires c f p]
  simp only [fixedTone,Tin.necessary,Tin.evidence,List.any_eq_true,List.mem_filter,
    quicker,Bool.and_eq_true,and_assoc,and_left_comm,and_comm]

def varies (x : Site) :=
  let p := x.verb.contour
  p != nighata p && !fixedTone x.verb.context.analysis (Tin.actual x.verb)

theorem varies_iff {x : Site} (a : Prepared x) : varies x = free x := by
  apply Bool.eq_iff_iff.mpr
  rw [status a]
  simp only [varies,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',← Bool.not_eq_true,
    fixed_iff _ _ x.verb.contour]

def index (w : Word) (xs : List Site) : Stack.Index :=
  if check w xs then (table (xs.map varies)).2 else Stack.empty

theorem table_eq (w : Word) (xs : List Site) (a : check w xs = true) :
    index w xs = (table (bits xs)).2 := by
  have h : xs.map varies = bits xs :=
    List.map_congr_left fun x hx => varies_iff (((eligible ..).mp a).1 x hx)
  rw [index,if_pos a,h]

theorem size_eq (w : Word) (xs : List Site) : (index w xs).size = count w xs := by
  by_cases h : check w xs = true
  · rw [table_eq _ _ h,count,if_pos h]
  · simp [count,index,h,Stack.empty]

theorem direct (w : Word) (xs : List Site) (i : Nat) :
    ((index w xs).get i).map (decode xs) = (contours w xs)[i]? := by
  rw [← at_index]
  by_cases h : check w xs = true
  · rw [table_eq _ _ h,find,if_pos h]
  · simp [find,index,h,Stack.empty]

theorem retrieve (c : Context) (ts : List Term) (ps : List Contour) :
    let xs := sites c ts
    Reading c ts ps ↔ ∃ i, ((index hi xs).get i).map (decode xs) = some ps ∧
      ∀ j, ((index hi xs).get j).map (decode xs) = some ps → j = i := by
  simp only [indexed_sentence,at_index,direct]

end Panini.Whole.CausalHi
