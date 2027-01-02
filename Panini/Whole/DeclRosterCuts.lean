import Panini.Whole.DeclRoster

/-!
# Recovering participants at the cuts of an unspaced utterance

At each cut the roster scanner attaches an identity to an ordinary
nominal tag. Forgetting those identities gives precisely a reading
of the original text with the same cuts, subject to one participant
test per tag and the separate overt role plan.

The local grant entails membership in the event's participant list.
It also entails that the controlling actor is independent, even if
none of the overt mentions has the agent role. The nonempty nominal
region supplies the first such grant.
-/

namespace Panini.Whole.DeclRosterCuts
open Batch
open B063 (Count)
open DeclRoster
open DeclChunk (Tag)
open DeclLexicon (Plan Need Required)

theorem grant {r : Context} {a : Nat} {first : Bool} {x : Pick}
    (h : test r a first x = true) : DeclGround.Grants r.facts a x.1 x.2.role := by
  simp only [test,DeclIntent.check,Bool.and_eq_true] at h
  exact (DeclGround.exact ..).mp h.1.2

theorem scan_iff (r : Context) (a : Nat) (m : Count) (first : Bool) (u : String) (x : Pick) :
    x ∈ scan r a m first u ↔ x.2 ∈ DeclChunk.read m first u ∧ test r a first x = true := by
  obtain ⟨i,z⟩ := x
  simp only [scan,Unknown.mem_unique,List.mem_flatMap,List.mem_map,List.mem_filter,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_,h,_,⟨_,k⟩,rfl,rfl⟩
    exact ⟨h,k⟩
  · rintro ⟨h,k⟩
    exact ⟨_,h,i,⟨DeclGround.participant (grant k),k⟩,rfl,rfl⟩

/-- The participant test reads the event, actor and names. It does not
consult the other slots, which are still unknown at the current cut. -/
theorem chart (r : Context) (a : Nat) (m : Count) (first : Bool) (u : String) (xs : Route) :
    xs ∈ DeclChart.read (scan r a m) first u.data ↔
      tags xs ∈ DeclListen.blocks m first u ∧
        DeclSlots.Match (DeclIntent.check (request r a [])) first (people r xs) (tags xs) := by
  induction xs generalizing first u with
  | nil => simp [tags,people,DeclSlots.Match,DeclListen.blocks,DeclChart.empty]
  | cons x xs ih =>
    rw [show tags (x :: xs) = x.2 :: tags xs from rfl,
      show people r (x :: xs) = party r x.1 :: people r xs from rfl,
      DeclChart.cons,DeclListen.cons,DeclSlots.Match]
    constructor
    · rintro ⟨p,t,_,e,h,g⟩
      obtain ⟨v,k⟩ := (scan_iff ..).mp h
      obtain ⟨b,d⟩ := (ih false (String.mk t)).mp g
      exact ⟨⟨String.mk p,String.mk t,String.ext (by simpa using e),v,b⟩,k,d⟩
    · rintro ⟨⟨p,t,rfl,v,b⟩,k,d⟩
      exact ⟨p.data,t.data,fun e => DeclChunk.nonempty v (String.ext e),
        String.data_append ..,(scan_iff ..).mpr ⟨v,k⟩,(ih false t).mpr ⟨b,d⟩⟩

theorem remaining (p : Plan) (s : Need) (first : Bool) (xs : Route) :
    DeclState.allows (machine p) s first xs = true ↔
      Required p s ((tags xs).map Tag.role) := by
  induction xs generalizing s first with
  | nil =>
    rcases s with ⟨_|_,_|_⟩ <;>
      simp [DeclState.allows,machine,DeclLexicon.machine,Required,tags]
  | cons x xs ih =>
    rw [DeclState.allows,show tags (x :: xs) = x.2 :: tags xs from rfl,
      List.map_cons,DeclLexicon.update]
    rw [show (machine p).step s first x = DeclLexicon.advance p s x.2.role from rfl]
    cases h : DeclLexicon.advance p s x.2.role <;> simp [ih]

theorem allows (p : Plan) (xs : Route) :
    DeclState.allows (machine p) initial true xs = true ↔
      DeclLexicon.Fits p ((tags xs).map Tag.role) := remaining ..

private theorem populated {m : Count} {u : String} {zs : List Tag}
    (h : zs ∈ DeclListen.blocks m true u) : zs ≠ [] ↔ u ≠ "" := by
  constructor
  · rintro ne rfl
    exact ne (List.mem_singleton.mp h)
  · rintro ne rfl
    exact ne ((DeclListen.empty ..).mp h)

theorem read_iff (r : Context) (a : Nat) (w : String) (xs : Route) :
    xs ∈ read r a w ↔ ready r a w = true ∧
      (∃ q e m, (tags xs,q,e,m) ∈ DeclListen.read w) ∧
      DeclLexicon.Fits r.plan ((tags xs).map Tag.role) ∧
      DeclSlots.Match (DeclIntent.check (request r a xs)) true (people r xs) (tags xs) := by
  simp only [DeclRoster.read,List.mem_flatMap,Option.mem_toList,List.mem_ite_nil_right,
    List.mem_filter,chart,allows]
  constructor
  · rintro ⟨⟨u,q,e,m⟩,j,⟨ne,h⟩,⟨b,d⟩,f⟩
    exact ⟨h,⟨q,e,m,(DeclListen.read_iff ..).mpr
      ⟨(populated b).mpr ne,u,(DeclListen.header_iff ..).mp j,b⟩⟩,f,d⟩
  · rintro ⟨h,⟨q,e,m,g⟩,f,d⟩
    obtain ⟨ne,u,j,b⟩ := (DeclListen.read_iff ..).mp g
    exact ⟨(u,q,e,m),(DeclListen.header_iff ..).mpr j,⟨(populated b).mp ne,h⟩,⟨b,d⟩,f⟩

theorem actor {r : Context} {a : Nat} {w : String} {xs : Route}
    (h : xs ∈ read r a w) : a ∈ actors r := by
  obtain ⟨_,⟨_,_,_,g⟩,_,d⟩ := (read_iff ..).mp h
  cases xs with
  | nil => exact ((DeclListen.read_iff ..).mp g).1 rfl |>.elim
  | cons x xs =>
    have k : test r a true x = true := d.1
    have p := DeclGround.principal (grant k)
    rw [actors,Unknown.mem_unique,List.mem_filter,DeclGround.agent_iff]
    exact ⟨p.1,p⟩

end Panini.Whole.DeclRosterCuts
