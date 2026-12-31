import Panini.Whole.BhujGrammar

/-!
# No collisions from forgetting the boundaries of a fixed analysis

For a supplied root and multiplicity, even the shorter first component
of a rival choice must differ somewhere before either whole block ends.
Consequently no later material can repair a mistaken first choice.
-/

namespace Panini.Whole.Bhuj

def chunk (a : Act) (d : Bool) (e : Next) (c : Choice) :=
  String.join (say d e (text a (suffix c)) c)

def audit (a : Act) (d : Bool) (e : Next) :=
  all.all fun c => all.all fun k =>
    decide (c = k) || !((chunk a d e c).data.isPrefixOf (chunk a d e k).data)

set_option maxHeartbeats 800000 in
theorem audited (a : Act) (d : Bool) (e : Next) : audit a d e = true := by
  cases a <;> cases d <;> cases e <;> decide +kernel

theorem anyChoice (c : Choice) : c ∈ all := by
  cases c with
  | gerund => decide
  | nasal u v => cases u <;> cases v <;> decide

theorem no_prefix (a : Act) (d : Bool) (e : Next) (c k : Choice)
    (h : (chunk a d e c).data <+: (chunk a d e k).data) : c = k := by
  have q := audited a d e
  simp only [audit,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',← Bool.not_eq_true,List.isPrefixOf_iff_prefix] at q
  exact (q c (anyChoice _) k (anyChoice _)).resolve_right (fun n => n h)

theorem separate (a : Act) (d : Bool) (e : Next) (c k : Choice) (p q : String)
    (h : chunk a d e c ++ p = chunk a d e k ++ q) : c = k ∧ p = q := by
  have j := congrArg String.data h
  rw [String.data_append,String.data_append] at j
  have z : c = k := by
    have t := List.prefix_append (chunk a d e c).data p.data
    rw [j] at t
    rcases List.prefix_or_prefix_of_prefix t (List.prefix_append _ _) with g|g
    · exact no_prefix _ _ _ _ _ g
    · exact (no_prefix _ _ _ _ _ g).symm
  subst k
  exact ⟨rfl,String.ext (List.append_cancel_left j)⟩

theorem unique {x : Main} {bs : List Block} {cs ds : List Choice}
    (h : Authorized x bs cs) (g : Authorized x bs ds)
    (w : render bs cs = render bs ds) : cs = ds := by
  induction bs generalizing cs ds with
  | nil => cases cs <;> cases ds <;> simp_all [Authorized]
  | cons b l ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      cases ds with
      | nil => contradiction
      | cons k ds =>
        have z := separate b.head.act (frequent b) (next l) c k (render l cs) (render l ds) w
        rw [z.1,ih h.2.2 g.2.2 z.2]

theorem recovery {r : Scene} {w : String} {cs ds : List Choice}
    (h : Derives r.main r.blocks cs w) (g : Derives r.main r.blocks ds w) : cs = ds := by
  obtain ⟨a,p⟩ := (normal ..).mp h
  obtain ⟨b,q⟩ := (normal ..).mp g
  exact unique a b (p.symm.trans q)

end Panini.Whole.Bhuj
