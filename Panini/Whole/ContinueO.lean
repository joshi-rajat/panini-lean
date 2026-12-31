import Panini.Whole.WordContact
import Panini.Whole.ProtectedO

/-!
# Finishing the open o boundary

Use source analysis from the singular address or the particle. Send all
nine designation rules to the same boundary. Only the pending action
goes on to expansion or loss of short a. Compare both complete words
and the intermediate decision with the specialized o derivation.
-/

namespace Panini.Whole.ContinueO
open ProtectedO Pragrhya
open Certified.Sandhi (Letter)

def right : ProtectedO.Next → WordContact.Next
  | .iti v => .iti v
  | .idam => .other .i [.p .d,.p .a,.p .m] false
  | .atra => .other .a [.p .t,.p .r,.p .a] false

theorem iti_iff (n : Next) : (right n).context = .nonVedicIti ↔ n = .iti false := by
  cases n with
  | iti v => cases v <;> decide
  | _ => decide

def word (q : Request) := form q.body q.source

theorem shapes (q : Request) (h : Domain q) :
    outcomes (word q) (right q.next).context =
      if particle q.source then [.marked]
      else if q.next = .iti false then [.plain,.marked] else [.plain] := by
  have e := (edge_iff _).mpr h.2
  rw [outcomes_shape]
  cases hs : q.source with
  | particle x =>
    rw [hs] at e
    have t : triggers (word q) (right q.next).context ≠ [] := by
      rw [Ne,triggers_empty_iff]
      exact fun deny => deny ⟨.particleO,by simp [word,hs,form,e,oral,Ground,Form.isParticle,Form.last]⟩
    rw [if_neg (by intro k; simp [word,hs,form] at k),if_neg (by
      intro k; simp [word,hs,form,Form.analysis] at k),if_neg t]
    rfl
  | nominal g n short =>
    have a := h.2
    rw [hs] at e a
    have sg := (Address.single g n).mpr ⟨a.1,a.2.1⟩
    have t : triggers (word q) (right q.next).context = [] ↔ q.next ≠ .iti false := by
      rw [triggers_empty_iff]
      constructor
      · exact fun no y => no ⟨.vocativeO,by
          simp [word,hs,form,e,oral,sg,Ground,Form.analysis,Form.last,iti_iff,y]⟩
      · rintro neq ⟨r,k⟩
        cases r <;> simp [word,hs,form,e,oral,sg,Ground,Form.analysis,Form.last,Form.isParticle,iti_iff,neq] at k
    simp only [particle, Bool.false_eq_true, if_false,t]
    by_cases b : q.next = .iti false <;>
      simp [word,hs,form,e,oral,sg,Form.analysis,Form.last,iti_iff,b]

def decision : Bool → WordContact.Decision
  | true => (.marked,.hold (WordContact.oral (.p .o)))
  | false => (.plain,.pending)

theorem steps (q : Request) (h : Domain q) :
    WordContact.step (word q) (right q.next) .plain = .pending ∧
    WordContact.step (word q) (right q.next) .marked =
      .hold (WordContact.oral (.p .o)) := by
  have e := (edge_iff _).mpr h.2
  have last : WordContact.phone (word q).last = .p .o := by
    cases hs : q.source <;> rw [hs] at e <;>
      simp [word,hs,form,e,oral,Form.last,WordContact.phone]
  have na : ¬ WordContact.VedicAng (word q) (right q.next) := by
    intro a
    rw [a.1] at last
    contradiction
  constructor
  · rw [WordContact.step,if_neg (mt (WordContact.special_iff ..).mp na)]
    simp [WordContact.regular,last,IkChain.offer?,IkChain.left?]
  · have vowel : Certified.Hiatus.Vowel (WordContact.oral (.p .o)) := ⟨_,rfl,by decide⟩
    simp [WordContact.step,last,WordContact.preserved _ _ _ vowel]

-- connects: Panini.Whole.WordContact | Panini.Whole.ProtectedO | actions | The common boundary procedure returns exactly the live branches of the specialized derivation.
theorem actions (q : Request) (h : Domain q) (d : WordContact.Decision) :
    d ∈ WordContact.run (word q) (right q.next) ↔ ∃ b, Permitted q b ∧ d = decision b := by
  obtain ⟨a,b⟩ := steps q h
  rw [WordContact.run,shapes q h]
  cases p : particle q.source <;> by_cases t : q.next = .iti false <;>
    simp [p,t,Bool.exists_bool,Permitted,decision,a,b] <;>
    simp_all

def finish (q : Request) (d : WordContact.Decision) : Option (Bool × List Letter) :=
  let f (b : Bool) (mid : List Letter) := (b,q.body.map Letter.ordinary ++ mid ++ q.next.tail)
  match d with
  | (.marked,.hold _) => some (f true [.ordinary (.p .o),Certified.Sandhi.basic q.next.onset])
  | (.plain,.pending) => (span q false).map (f false)
  | _ => none

def derive (q : Request) : List (Bool × List Letter) :=
  if exposed q then (WordContact.run (word q) (right q.next)).filterMap (finish q) else []

theorem complete_branch (q : Request) (h : Domain q) (b : Bool) :
    finish q (decision b) = some (b,surface q b) := by
  cases b with
  | true => rfl
  | false =>
    simp only [finish,decision,span_eq _ _ h,surface]
    rfl

-- connects: Panini.Whole.WordContact | Panini.Whole.ProtectedO | checked | Completing the pending junction and reading the protected branch yields exactly the designated histories and both full words.
theorem checked (q : Request) (b : Bool) (ys : List Letter) :
    (b,ys) ∈ derive q ↔ Reading q b ys := by
  rw [derive]
  split
  · rename_i p
    have h := (exposed_iff _).mp p
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨d,k,e⟩
      obtain ⟨v,vp,rfl⟩ := (actions _ h _).mp k
      rw [complete_branch _ h] at e
      cases e
      exact ⟨h,vp,rfl⟩
    · rintro ⟨_,g,rfl⟩
      exact ⟨_,(actions _ h _).mpr ⟨b,g,rfl⟩,complete_branch _ h _⟩
  · rename_i p
    simp [ProtectedO.Reading,mt (exposed_iff _).mpr p]

theorem agreement (q : Request) (b : Bool) (ys : List Letter) :
    (b,ys) ∈ derive q ↔ (b,ys) ∈ ProtectedO.run q := by
  rw [checked,ProtectedO.checked]

theorem productive (q : Request) :
    (∃ b ys, (b,ys) ∈ derive q) ↔ Domain q := by
  simp only [checked, ← ProtectedO.progress]

theorem distinguish (q : Request) :
    (∃ b u c v, (b,u) ∈ derive q ∧ (c,v) ∈ derive q ∧ u ≠ v) ↔
      Domain q ∧ particle q.source = false ∧ q.next = .iti false := by
  rw [← ProtectedO.alternatives]
  simp only [checked,Pass.realizes]
  constructor
  · rintro ⟨b,u,c,v,x,y,ne⟩
    exact ⟨u,⟨b,x⟩,v,⟨c,y⟩,ne⟩
  · rintro ⟨u,⟨b,x⟩,v,⟨c,y⟩,ne⟩
    exact ⟨b,u,c,v,x,y,ne⟩

/-- The two programs enumerate the two readings in opposite orders. -/
theorem wind :
    derive (Examples.wind (.iti false)) =
      [(false,surface (Examples.wind (.iti false)) false),
       (true,surface (Examples.wind (.iti false)) true)] ∧
    derive (Examples.wind (.iti true)) =
      [(false,surface (Examples.wind (.iti true)) false)] ∧
    derive (Examples.aho (.iti false)) =
      [(true,surface (Examples.aho (.iti false)) true)] := by
  exact ⟨rfl,rfl,rfl⟩

end Panini.Whole.ContinueO
