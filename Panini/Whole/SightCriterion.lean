import Panini.Whole.SightRead

/-!
# Eliminate the spelling tests from the ambiguity criterion

The ordinary class allows any supported short-a spelling. The second
class contains the four an and two in entries of StemAlternation.
For a fixed number category, a direct-case form in these paradigms
can do both jobs exactly in the dual or in the neuter.
-/

namespace Panini.Whole.Sight
open Batch Grammar Derivation
open B063 (Count)

def Neuter : Nouns.Entry → Prop
  | .ordinary _ g => g = .neuter
  | .alternating _ => False

private theorem alternative (r : StemAlternation.Lexeme) (n : Count) :
    ∀ w ∈ StemAlternation.forms r .nom n,
      (w ∈ StemAlternation.forms r .acc n ↔ n = .du) := by
  cases r <;> rename_i a <;> cases a <;> cases n <;> decide +kernel

theorem direct (e : Nouns.Entry) (n : Count) (w : String)
    (h : (.nom,n) ∈ Nouns.analyze e w) :
    (.acc,n) ∈ Nouns.analyze e w ↔ n = .du ∨ Neuter e := by
  cases e with
  | ordinary s g =>
    change (.nom,n) ∈ Paradigm.analyze s g w at h
    change (.acc,n) ∈ Paradigm.analyze s g w ↔ _
    cases b : Integration.Retroflex.base? s with
    | none => simp [Paradigm.analyze,b] at h
    | some q =>
      simp only [Paradigm.analyze,b,Paradigm.mem_search_iff] at h
      rw [Paradigm.analyze_exact b h]
      cases g <;> cases n <;> simp only [Neuter] <;> decide
  | alternating r =>
    have f (c : B063.Case) : (c,n) ∈ Nouns.analyze (.alternating r) w ↔
        w ∈ StemAlternation.forms r c n := by
      have t : (c,n) ∈ B063.allCells := by cases c <;> cases n <;> decide
      simp [Nouns.analyze,StemAlternation.analyse,t]
    rw [f]
    simpa only [Neuter,or_false] using alternative r n w ((f _).mp h)

theorem collision (p : Participant) (n : Count) (k : Nominal.Numbered p.count n) :
    (∃ w, Both p w) ↔ p.noun.Available ∧ (n = .du ∨ Neuter p.noun) := by
  constructor
  · rintro ⟨w,⟨j,t,a⟩,m,u,b⟩
    obtain rfl := Construction.number_unique k t
    obtain rfl := Construction.number_unique k u
    exact ⟨((usable p .nom).mp ⟨w,n,k,a⟩).1,(direct _ _ _ a).mp b⟩
  · rintro ⟨g,h⟩
    obtain ⟨w,m,t,a⟩ := (usable p .nom).mpr ⟨g,(Alternating.has_number _).mpr ⟨n,k⟩⟩
    obtain rfl := Construction.number_unique k t
    exact ⟨w,⟨n,k,a⟩,n,k,(direct _ _ _ a).mpr h⟩

def Ambiguous (x : Scene) :=
  Domain x ∧ (x.first.count = 2 ∧ x.second.count = 2 ∨
    Neuter x.first.noun ∧ Neuter x.second.noun ∧ SameNumber x.first x.second)

theorem criterion (x : Scene) :
    (∃ w, analyses x w = [.first,.second]) ↔ Ambiguous x := by
  simp only [reversal]
  constructor
  · rintro ⟨w,d,t,⟨n,p,q,_⟩,a,b⟩
    obtain ⟨f,u⟩ := (collision _ _ p).mp ⟨_,a⟩
    obtain ⟨s,v⟩ := (collision _ _ q).mp ⟨_,b⟩
    refine ⟨⟨d,t,⟨f,(Alternating.has_number _).mpr ⟨_,p⟩⟩,s,
      (Alternating.has_number _).mpr ⟨_,q⟩⟩,?_⟩
    by_cases e : n = .du
    · subst n
      exact .inl ⟨p,q⟩
    · exact .inr ⟨u.resolve_left e,v.resolve_left e,n,p,q⟩
  · rintro ⟨⟨d,t,f,s⟩,r⟩
    have k : ∃ n, Nominal.Numbered x.first.count n ∧ Nominal.Numbered x.second.count n ∧
        (n = .du ∨ Neuter x.first.noun) ∧ (n = .du ∨ Neuter x.second.noun) := by
      rcases r with ⟨p,q⟩ | ⟨a,b,n,p,q⟩
      · exact ⟨.du,p,q,.inl rfl,.inl rfl⟩
      · exact ⟨n,p,q,.inr a,.inr b⟩
    obtain ⟨n,p,q,a,b⟩ := k
    obtain ⟨u,j⟩ := (collision _ _ p).mpr ⟨f.1,a⟩
    obtain ⟨v,h⟩ := (collision _ _ q).mpr ⟨s.1,b⟩
    exact ⟨(u,v,finite x.action n),d,t,⟨n,p,q,rfl⟩,j,h⟩

end Panini.Whole.Sight
