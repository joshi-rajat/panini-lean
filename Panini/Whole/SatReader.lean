import Panini.Whole.SatObject

/-!
# Recovering object histories given a participial governor

The reader starts with an unknown dependent noun and an analyzed
governor. The two demonstration inputs both give śatṛ. They differ
in derivational origin, with consequences for the object of dviṣ.
-/

namespace Panini.Whole.Participle
open Batch Certified Nouns
open B063 (Case Count)

def aligned := test.along (Prod.fst : Object × Entry → Object)
def analyses (i : Object) (w : String) := Lexical.analyze aligned i w
def histories (i : Object) (w : String) := Lexical.explain aligned false i w

def valid (i : Object) (w : String) (r : Unknown.Reading) (h : History) :=
  let q : Context (Object × Entry) := ⟨(i,r.1),r.1,Lexical.representative r.2.2⟩
  replay aligned false q (r.2,q.ask r.2.1,h) w

theorem valid_iff (i : Object) (w : String) (r : Unknown.Reading) (h : History) :
    valid i w r h = true ↔ (r,h) ∈ histories i w := by
  rcases r with ⟨e,c,n⟩
  exact (Lexical.replay_iff aligned false i w e c n _ h).symm.trans
    (and_iff_left (Lexical.represents n))

theorem analysis (i : Object) (w : String) (e : Entry) (c : Case) (n : Count) :
    (e,c,n) ∈ analyses i w ↔ (e,c,n) ∈ Unknown.identify w ∧ Allowed i c := by
  rw [analyses,Lexical.criteria,Unknown.identify_iff]
  exact and_congr_right fun _ => permits i n c

-- connects: Panini.Whole.SatObject | Panini.Whole.Lexical | every_count | A recovered object history replays at exactly the compatible cardinalities in the original grammar.
theorem every_count (i : Object) (w : String) (e : Entry) (c : Case) (n : Count)
    (k : Nat) (h : History) :
    (valid i w (e,c,n) h = true ∧ Nominal.Numbered k n) ↔
      (((c,n),⟨e,c,k⟩,h),w) ∈ (grammar test.plan false).run ⟨i,e,k⟩ := by
  rw [valid_iff,histories,Lexical.replay_iff,Nouns.replay_iff,Nouns.full,Nouns.full]
  rfl

theorem ambiguous_readings (i : Object) (w : String) (e f : Entry) (n m : Count) :
    (e,.gen,n) ∈ analyses i w ∧ (f,.acc,m) ∈ analyses i w ↔
      Ready i ∧ i.source.independent = true ∧
        e = f ∧ n = .sg ∧ m = .pl ∧ (w,e) ∈ Dependent.clashes := by
  rw [analysis,analysis]
  constructor
  · rintro ⟨⟨g,r,a|b⟩,⟨k,_⟩⟩
    · contradiction
    · exact ⟨r,b.1,(Dependent.exact_clashes _ _ _ _ _).mp ⟨g,k⟩⟩
  · rintro ⟨r,b,y⟩
    obtain ⟨g,k⟩ := (Dependent.exact_clashes _ _ _ _ _).mpr y
    exact ⟨⟨g,r,.inr ⟨b,rfl⟩⟩,⟨k,r,.inl rfl⟩⟩

def enemy : Habitual.Query :=
  {stem := .root "dviṣ",readings := [.enemy],
   result := .give [.base (.root "dviṣ"),.krt "śatṛ"]}

def address : KrtQualifications.PresentUse :=
  {beforeStep := .lat,pada := .parasmai,participant := 1,act := 7,
   target := .agrees 1 .first,vocatives := [1],afterStep := .shatr}

def direct : Object := ⟨.direct enemy 7 1,2,[],[]⟩
def substituted : Object := ⟨.replacement address "dviṣ" true,2,[],[]⟩

def king := Entry.alternating (.anStem .king)

theorem controls :
    direct.source.sign = substituted.source.sign ∧
    analyses direct "rājñaḥ" = [(king,.acc,.pl),(king,.gen,.sg)] ∧
    analyses substituted "rājñaḥ" = [(king,.acc,.pl)] ∧
    options address = [.shatr] ∧
    options {address with vocatives := [2]} = [.shatr,.lat] ∧
    options {address with vocatives := [],links := [(7,.cause,.action 8)]} = [.shatr] ∧
    options {address with vocatives := [],links := [(7,.cause,.action 7)]} = [.shatr,.lat] ∧
    check {direct with source := .direct {enemy with present := false} 7 1} = false ∧
    check {direct with source := .direct {enemy with readings := []} 7 1} = false ∧
    check {direct with source := .direct {enemy with result := .give [.krt "śatṛ"]} 7 1} = false ∧
    check {direct with marks := [⟨target direct,some .ting⟩]} = false ∧
    check {substituted with source := .replacement {address with afterStep := .shanac} "dviṣ" true} = false := by
  decide +kernel

end Panini.Whole.Participle
