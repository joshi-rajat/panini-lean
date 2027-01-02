import Panini.ReadingContrast
import Panini.Whole.QuestionName

/-!
# Can a disputed suffix still be detected after inflection?

The strict 3.3.120 test requires a name. The extended resolver also admits
the Kāśikā's non-name river example. ReadingContrast compares the grants.
Here each grant must survive the actual ñit test for final ṝ, then the
ordinary masculine paradigm, including both realizations at pause.

Inputs are an analyzed constituent, its denoted role and gender, conventional
status, topic, transitivity, case and cardinality. Only the ava + tṝ/stṝ
ghañ derivations are queried. No assumption about all other non-name uses,
alternative suffixes, external sandhi, accent or lexical attestation of a
particular inflected form. Compare the two stems and the river use in
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.120.htm
-/

namespace Panini.Whole.FordWord
open Batch Certified InstrumentNames ReadingContrast

def onset (x : Frame) := x.site.root.toList.dropLast

def trial (x : Frame) : VerbAlternation.Site :=
  let c := Integration.Retroflex.project (x.site.root.toList.getLast?.getD '?')
  { left := onset x, trial := c, right := [], a := QuestionName.suffix .ghan,
    out := onset x ++ VerbAlternation.vrddhi c }

def realize (x : Frame) :=
  x.site.left ++ String.mk ((trial x).out.map (fun c => if c = 'A' then 'ā' else c))
    ++ QuestionName.heard .ghan

def Allowed (broader : Bool) (x : Frame) :=
  (IL x ∧ x.site.left = "ava" ∧ (x.site.root = "tṝ" ∨ x.site.root = "stṝ") ∧
     x.naming = true) ∨ (broader = true ∧ RiverException x)

def grant (broader : Bool) (x : Frame) (t : Bool) :=
  if broader then extended x t else strict x

theorem grant_iff (b : Bool) (x : Frame) (t : Bool) :
    grant b x t = true ↔ Allowed b x := by
  cases b <;> simp [grant,Allowed,additional_iff,strict,exactFord.iff_spec,Ford]

theorem roots {b x} (h : Allowed b x) :
    x.site.left = "ava" ∧ (x.site.root = "tṝ" ∨ x.site.root = "stṝ") := by
  rcases h with ⟨_,l,r,_⟩|⟨_,l,r,_⟩
  · exact ⟨l,r⟩
  · exact ⟨l,.inl r⟩

def base (x : Frame) := if x.site.root = "tṝ" then "avatār" else "avastār"

theorem grade {b x} (h : Allowed b x) :
    VerbAlternation.lastRun (trial x) = true ∧ realize x = base x ++ "a" ∧
    Nominal.BaseOf (base x ++ "a") (base x) := by
  obtain ⟨l,r⟩ := roots h
  rw [VerbAlternation.exactLast.iff_spec,← Nominal.parse_iff]
  have mark : VerbAlternation.Marked (QuestionName.suffix .ghan) :=
    (QuestionName.markers .ghan (.inr rfl)).2.2.mpr rfl
  refine ⟨⟨mark,rfl,⟨['A','r'],?_,?_⟩⟩,?_⟩ <;> rcases r with h|h <;>
    simp only [trial,realize,onset,base,h,l,VerbAlternation.Raised] <;> decide +kernel

def stems (b : Bool) (x : Frame) (t : Bool) : List String :=
  if grant b x t && VerbAlternation.lastRun (trial x) then [realize x] else []

-- connects: Panini.Certified.InstrumentNames | Panini.Certified.VerbAlternation | stems_iff | A live ghañ license and the marker in its citation yield the raised stem.
theorem stems_iff (b : Bool) (x : Frame) (t : Bool) (s : String) :
    s ∈ stems b x t ↔ Allowed b x ∧ s = base x ++ "a" := by
  by_cases h : Allowed b x
  · obtain ⟨g,r,_⟩ := grade h
    simp [stems,grant_iff,h,g,r]
  · simp [stems,grant_iff,h]

def run (b : Bool) (x : Frame) (t : Bool) (c : B063.Case) (k : Nat) :=
  (stems b x t).flatMap fun s => (Nominal.grammar false).outputs ⟨s,.masc,c,k⟩

def Cell (x : Frame) (c : B063.Case) (k : Nat) (w : String) :=
  ∃ n, Nominal.Numbered k n ∧
    (c,n) ∈ Grammar.Paradigm.analyze (base x ++ "a") .masc w

-- connects: Panini.ReadingContrast | Panini.Whole.Nominal | sound_complete | All and only the case forms with a licensed interpretation of the crossing or spreading event.
theorem sound_complete (b : Bool) (x : Frame) (t : Bool) (c : B063.Case) (k : Nat)
    (w : String) : w ∈ run b x t c k ↔ Allowed b x ∧ Cell x c k w := by
  simp only [run,List.mem_flatMap,stems_iff,Nominal.words,Nominal.inverse]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,h⟩
    exact ⟨a,h⟩
  · rintro ⟨a,h⟩
    exact ⟨_,⟨a,rfl⟩,h⟩

theorem progress (b : Bool) (x : Frame) (t : Bool) (c : B063.Case) (k : Nat) :
    (∃ w, w ∈ run b x t c k) ↔ Allowed b x ∧ 0 < k := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨a,n,nk,_⟩ := (sound_complete ..).mp h
    exact ⟨a,by cases n <;> simp [Nominal.Numbered] at nk <;> omega⟩
  · rintro ⟨a,hk⟩
    let y : Nominal.Request := ⟨base x ++ "a",.masc,c,k⟩
    have d : Nominal.Domain y := ⟨⟨_,(grade a).2.2⟩,hk⟩
    obtain ⟨h,w,q⟩ := ((Nominal.grammar false).progress y).mp d
    exact ⟨w,(sound_complete ..).mpr ⟨a,(Nominal.inverse y w).mp ⟨h,q⟩⟩⟩

theorem difference (x : Frame) (t : Bool) (c : B063.Case) (k : Nat) :
    (∃ w, w ∈ run true x t c k ∧ w ∉ run false x t c k) ↔
      RiverException x ∧ 0 < k := by
  constructor
  · rintro ⟨w,h,n⟩
    have hk := ((progress ..).mp ⟨w,h⟩).2
    rcases (sound_complete ..).mp h with ⟨a|⟨_,r⟩,q⟩
    · exact False.elim (n ((sound_complete ..).mpr ⟨Or.inl a,q⟩))
    · exact ⟨r,hk⟩
  · rintro ⟨r,hk⟩
    obtain ⟨w,h⟩ := (progress true x t c k).mpr ⟨Or.inr ⟨rfl,r⟩,hk⟩
    refine ⟨w,h,fun f => ?_⟩
    rcases ((sound_complete ..).mp f).1 with ⟨_,_,_,n⟩|⟨e,_⟩
    · exact Bool.noConfusion (n.symm.trans r.2.2.2.2.1)
    · cases e

theorem persists {x : Frame} (r : RiverException x) (t : Bool) (c : B063.Case)
    {k : Nat} (hk : 0 < k) :
    (run true x t c k).length = (if c = .abl ∧ k = 1 then 2 else 1) ∧
    run false x t c k = [] := by
  have a : Allowed true x := Or.inr ⟨rfl,r⟩
  have no : ¬ Allowed false x := by
    rintro (⟨_,_,_,n⟩|⟨e,_⟩)
    · exact Bool.noConfusion (n.symm.trans r.2.2.2.2.1)
    · cases e
  have yes := (grant_iff true x t).mpr a
  have neg := mt (grant_iff false x t).mp no
  obtain ⟨g,e,h⟩ := grade a
  let y : Nominal.Request := ⟨base x ++ "a",.masc,c,k⟩
  simp only [run,stems,yes,Bool.true_and,g,ite_true,e,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,Bool.and_eq_true,neg,false_and,Bool.false_eq_true,ite_false,and_true]
  change ((Nominal.grammar false).outputs y).length = _
  rw [Pass.outputs,List.length_map]
  obtain ⟨n,hn⟩ : ∃ n, Nominal.Numbered k n := by
    by_cases h1 : k = 1
    · exact ⟨.sg,h1⟩
    by_cases h2 : k = 2
    · exact ⟨.du,h2⟩
    exact ⟨.pl,show 3 ≤ k by omega⟩
  rw [Nominal.multiplicity false y (base x) n h hn]
  have sg : n = .sg ↔ k = 1 := by
    cases n <;> simp [Nominal.Numbered] at hn ⊢ <;> omega
  simp only [y,sg]

def river := exampleFrame "ava" "tṝ" .locus .riverFord false

theorem checks :
    run false river true .instr 1 = [] ∧
    run true river true .instr 1 = ["avatāreṇa"] ∧
    run true river false .abl 1 = ["avatārāt","avatārād"] ∧
    run false (exampleFrame "ava" "stṝ" .instrument) false .nom 1 = ["avastāraḥ"] ∧
    run true {river with topic := .other} true .nom 1 = [] ∧
    run true river true .nom 0 = [] := by
  decide +kernel

end Panini.Whole.FordWord
