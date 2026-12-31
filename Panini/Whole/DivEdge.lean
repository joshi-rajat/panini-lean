import Panini.Whole.ShortGrantCount

/-!
# A word boundary created by nominal div

Start from an analyzed pada including any earlier members. The input
must have the lexical identity and the actual ending div. Test the
pada-final substitution, license a local edit at the new i+u only,
then check the resulting u before the next word. The interior is
otherwise fixed. Only the single-boundary choices of ShortGrant
are in scope after the change, without additional lexical overrides.
-/

namespace Panini.Whole.DivEdge
open Certified Batch.B126
open WordContact (Next Phrase)
open ShortGrant (Conditions)

structure Input where
  nominal : Bool
  lexical : String
  padaEnd : Bool
  stem : Form

def Domain (q : Input) (pre : Form) :=
  q.nominal = true ∧ q.lexical = "div" ∧ q.padaEnd = true ∧
    q.stem = pre ++ [.p .d,.p .i,.p .v]

def candidate (q : Input) (mid : Form) : Hiatus.Div :=
  ⟨q.nominal,q.lexical,q.padaEnd,q.stem,mid⟩

def intermediate (pre : Form) : Form := pre ++ [.p .d,.p .i,.p .u]
def internal (pre : Form) : Form := pre ++ [.p .d,.p .y,.p .u]

def edited (q : Input) := q.stem.dropLast ++ [.p .u]

theorem correct (q : Input) (mid : Form) :
    Hiatus.divRun (candidate q mid) = true ↔ ∃ pre, Domain q pre ∧ mid = intermediate pre := by
  rw [Hiatus.exactDiv.iff_spec]
  constructor
  · rintro ⟨a,b,c,p,e,k⟩
    exact ⟨p,⟨a,b,c,e.symm⟩,k⟩
  · rintro ⟨p,⟨a,b,c,e⟩,k⟩
    exact ⟨a,b,c,p,e.symm,k⟩

def prefixOf (q : Input) := q.stem.dropLast.dropLast.dropLast

theorem reconstruction {q : Input} {pre : Form} (ok : Domain q pre) :
    prefixOf q = pre ∧ edited q = intermediate pre := by
  simp only [prefixOf,edited,ok.2.2.2,intermediate]
  simp [List.dropLast_append_of_ne_nil]

def glide (pre : Form) : IkChain.Move :=
  ⟨(pre ++ [.p .d],.p .i,.p .u,[]),⟨.y,.glide,[.p .y,.p .u]⟩⟩

-- connects: Panini.Certified.Hiatus | Panini.Whole.IkChainOrder | enabled | The output of the nominal replacement licenses a checked move at its last two positions.
theorem enabled (q : Input) (mid : Form) (e : Hiatus.divRun (candidate q mid) = true) :
    IkChain.Step mid (glide (prefixOf q)) ∧
      (glide (prefixOf q)).target = internal (prefixOf q) := by
  obtain ⟨pre,d,rfl⟩ := (correct ..).mp e
  rw [(reconstruction d).1]
  refine ⟨⟨?_,(IkChain.offer_iff ..).mp ?_⟩,?_⟩
  · simp [IkChain.Move.source,glide,intermediate]
  · rfl
  · simp [IkChain.Move.target,glide,internal]

def convert : Phone → Pragrhya.Phone
  | .p src => .listed src
  | .aa => .longA | .ii => .longI | .uu => .longU | .rr => .longR

def inputOf (xs : Form) : Pragrhya.Form :=
  .word (xs.dropLast.map convert) (convert (xs.getLast?.getD (.p .a))) {}

def word (pre : Form) : Pragrhya.Form :=
  .word (((pre ++ [Phone.p .d,Phone.p .y]) : Form).map convert) (.listed .u) {}

theorem input_eq (pre : Form) : inputOf (internal pre) = word pre := by
  simp [inputOf,internal,word,List.dropLast_append_of_ne_nil,List.getLast?_append,convert]

def run (q : Input) (n : Next) (c : Conditions) : List Phrase :=
  let mid := edited q
  let m := glide (prefixOf q)
  if Hiatus.divRun (candidate q mid) && (IkChain.choices mid).contains m then
    ShortGrant.answers (inputOf m.target) n c
  else []

theorem result (q : Input) (n : Next) (c : Conditions) (pre : Form) (h : Domain q pre) :
    run q n c = ShortGrant.answers (word pre) n c := by
  have a := reconstruction h
  have b := (correct q (edited q)).mpr ⟨pre,h,a.2⟩
  obtain ⟨s,t⟩ := enabled q _ b
  have k := (IkChain.step_iff ..).mpr s
  simp only [run,b,Bool.true_and,List.contains_iff_mem,k,if_true,t,input_eq]
  rw [a.1]

theorem reject (q : Input) (n : Next) (c : Conditions) (h : ¬ ∃ pre, Domain q pre) :
    run q n c = [] := by
  have e : Hiatus.divRun (candidate q (edited q)) ≠ true := by
    intro k
    obtain ⟨p,d,_⟩ := (correct ..).mp k
    exact h ⟨p,d⟩
  simp [run,e]

def Allowed (pre : Form) (n : Next) (c : Conditions) (ys : Phrase) :=
  WordContact.Spells (word pre) n ys ∨
    (WordContact.Entitled (word pre) n .plain ∧ (∃ r, ShortGrant.Ground .u n c r) ∧
     ys = WordContact.join (word pre) n [WordContact.oral (.p .u),WordContact.oral n.onset])

-- connects: Panini.Whole.IkChainOrder | Panini.Whole.ShortGrant | sound_complete | Every permitted junction extends the nominal substitution and the newly exposed internal glide. Other sources are rejected.
theorem sound_complete (q : Input) (n : Next) (c : Conditions) (ys : Phrase) :
    ys ∈ run q n c ↔ ∃ pre, Domain q pre ∧ Allowed pre n c ys := by
  have out (pre : Form) (h : Domain q pre) :
      ys ∈ run q n c ↔ Allowed pre n c ys := by
    rw [result _ _ _ _ h,ShortGrant.answers_iff,ShortGrant.surfaces_exact _ _ _ .u rfl]
    rfl
  constructor
  · intro k
    by_cases e : ∃ pre, Domain q pre
    · obtain ⟨p,h⟩ := e
      exact ⟨p,h,(out p h).mp k⟩
    · simp [reject _ _ _ e] at k
  · rintro ⟨p,h,k⟩
    exact (out p h).mpr k

theorem size (q : Input) (n : Next) (c : Conditions) (pre : Form) (h : Domain q pre) :
    (run q n c).length = if ShortGrant.reasons (word pre) n c = [] then 1 else 2 := by
  rw [result _ _ _ _ h,ShortGrant.count _ _ _ .u rfl]
  simp [word]

theorem ordinary (pre : Form) (n : Next) : WordContact.Entitled (word pre) n .plain := by
  rw [← WordContact.outcome_iff,Pragrhya.mem_outcomes_iff,Pragrhya.Licensed]
  left
  rintro ⟨r,e⟩
  cases r <;> simp [Pragrhya.Ground,word,Pragrhya.Form.analysis,
    Pragrhya.Form.last,Pragrhya.Form.isParticle] at e

theorem alternatives (q : Input) (n : Next) (c : Conditions) :
    (run q n c).length = 2 ↔ (∃ pre, Domain q pre) ∧
      ((TimedIk.sameFamily .u n.head = false ∧ Sound.s ∉ c.markers ∧ c.fixed = false) ∨
       n.head = .«ṛ» ∨ n.head = .«ḷ») := by
  by_cases a : ∃ pre, Domain q pre
  · rw [and_iff_right a]
    obtain ⟨pre,h⟩ := a
    rw [result _ _ _ _ h,ShortGrant.two _ _ _ .u rfl,and_iff_right (by simp [word]),
      and_iff_right (ordinary pre n)]
    constructor
    · rintro ⟨r,k⟩
      cases r with
      | dissimilar => exact .inl k
      | liquid => exact .inr k
    · rintro (k|k)
      · exact ⟨.dissimilar,k⟩
      · exact ⟨.liquid,k⟩
  · simp [a,reject _ _ _ a]

theorem distinct (q : Input) (n : Next) (c : Conditions) : (run q n c).Nodup := by
  by_cases a : ∃ pre, Domain q pre
  · obtain ⟨pre,h⟩ := a
    rw [result _ _ _ _ h]
    exact ShortGrant.answers_unique _ _ _ .u rfl
  · simp [reject _ _ _ a]

theorem productive (q : Input) (n : Next) (c : Conditions) :
    run q n c ≠ [] ↔ ∃ pre, Domain q pre := by
  by_cases a : ∃ pre, Domain q pre
  · obtain ⟨p,h⟩ := a
    rw [← List.length_pos_iff,size _ _ _ _ h]
    split <;> exact iff_of_true (by decide) ⟨p,h⟩
  · simp [reject _ _ _ a,a]

end Panini.Whole.DivEdge
