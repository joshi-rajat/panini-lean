import Panini.Whole.PronounVeto

/-!
One lexical analysis, two cells of its masculine short-a plural paradigm.
PronounVeto.witness needs a Permitted status for the requested cell. Here
the caller supplies neither status. We compute the initial designation by
1.1.27, recognize the lexical scope of 1.1.33, and test *joint* proposals
by 1.1.44 before passing both decisions to PronounVeto.resolve. The two
sites are inquiries about the same lexeme, not words in a sentence.

Kāśikā on 1.1.44 orders cancellation before choice. On 1.1.33 it limits
the option to jas, contrasting already listed nema with prathama, and
attests neme / nemāḥ and prathame / prathamāḥ.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.44.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.33.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
The last reference covers 7.1.17, 52 and 54. The paired results below
are predictions at the technical ending stage (jas or śī, nuṭ or suṭ
with ām). No surface phonology, compounds, proper names or tayap.
Sarva and vṛkṣa are fixed controls outside this lexical option.
-/
namespace Panini.Whole.BasisChoice

open Certified.PronounScope PronounVeto

inductive Word where
  | prathama | nema | sarva | vrksa
  deriving DecidableEq

def head : Word → Head
  | .prathama => .prathama
  | .nema => .nema
  | .sarva => .sarva
  | .vrksa => .vrksa

def ask (w : Word) (n : Nat) (r : PronounVeto.Row) : Input := ⟨.simple (head w),r,n,.direct⟩

/-- Site 0 is work on jas. Site 1 is work on genitive plural ām. -/
def sites (j g : Bool) : List Nat :=
  (if j then [0] else []) ++ (if g then [1] else [])

private theorem focus (p j g : Bool) :
    varyOne ⟨sites p p,0,sites j g⟩ = true ↔ g = p := by
  rw [exactVibhasa.iff_spec]
  constructor
  · intro h
    have one := h 1 (show (1 : Nat) ≠ 0 by decide)
    cases j <;> cases g <;> cases p <;> simp [sites] at one ⊢
  · rintro rfl i hi
    change i ≠ 0 at hi
    cases j <;> cases g <;> simp [sites,hi]

def selectPair (w : Word) (j g : Bool) : Bool :=
  let p := byGana (carrier (ask w 0 .nom))
  let allow := firstGroup ⟨.stem (head w).title,.other,.common,.changeJas⟩
  (allow && varyOne ⟨sites p p,0,sites j g⟩) ||
    (!allow && sameSites (sites p p) (sites j g))

def listed (w : Word) := w == .nema || w == .sarva

theorem selection_iff (w : Word) (j g : Bool) :
    selectPair w j g = true ↔
      ((j = false ∧ w ≠ .sarva) ∨ (j = true ∧ w ≠ .vrksa)) ∧ g = listed w := by
  simp only [selectPair,Bool.or_eq_true,Bool.and_eq_true,focus]
  cases w <;> cases j <;> cases g <;> decide

private theorem domain_iff (w : Word) (n : Nat) (r : PronounVeto.Row) :
    Domain (ask w n r) ↔ 3 ≤ n := by simp [Domain,ask]

/-- Derive the missing premises for the two actual recorded runs. -/
-- connects: Panini.Certified.PronounScope | Panini.Whole.PronounVeto | traces | A single 1.1.44 decision supplies both designation witnesses while leaving the genitive fixed.
theorem traces (w : Word) (n : Nat) (j g : Bool) (hn : 3 ≤ n)
    (hs : selectPair w j g = true) :
    (((),(cell (ask w n .nom),j),()),required .nom j) ∈ grammar.run (ask w n .nom) ∧
    (((),(cell (ask w n .gen),g),()),required .gen g) ∈ grammar.run (ask w n .gen) := by
  have ok : Permitted (ask w n .nom) j ∧ Permitted (ask w n .gen) g := by
    rw [← statuses_iff,← statuses_iff]
    change j ∈ statuses (ask w 0 .nom) ∧ g ∈ statuses (ask w 0 .gen)
    rw [selection_iff] at hs
    revert hs
    cases w <;> cases j <;> cases g <;> decide
  exact ⟨witness _ j ((domain_iff w n .nom).mpr hn) ok.1,
    witness _ g ((domain_iff w n .gen).mpr hn) ok.2⟩

def candidates : List (Bool × Bool) :=
  [(false,false),(false,true),(true,false),(true,true)]

/-- Four finite tests, then two nonrecursive inflection calls per survivor. -/
def run (w : Word) (n : Nat) : List (Ending × Ending) :=
  if accepted (ask w n .nom) then
    (candidates.filter fun t => selectPair w t.1 t.2).map fun t =>
      (resolve .jas t.1,resolve (.am false) t.2)
  else []

-- connects: Panini.Certified.PronounScope | Panini.Whole.PronounVeto | complete | The jas decision can switch the nominative between retention and śī but never exchanges nuṭ and suṭ in the same paradigm.
theorem complete (w : Word) (n : Nat) (a b : Ending) :
    (a,b) ∈ run w n ↔ 3 ≤ n ∧
      ((a = retained ∧ w ≠ .sarva) ∨ (a = shi ∧ w ≠ .vrksa)) ∧
      b = (if listed w then .genitive sam else .genitive nam) := by
  have all (j g : Bool) : (j,g) ∈ candidates := by cases j <;> cases g <;> decide
  unfold run
  split
  next h =>
    rw [accepted_iff,domain_iff] at h
    simp only [h,true_and,List.mem_map,Prod.exists,List.mem_filter,all,
      selection_iff,Prod.mk.injEq,resolve_eq]
    have gen : required .gen (listed w) =
        (if listed w then .genitive sam else .genitive nam) := by
      cases listed w <;> rfl
    constructor
    · rintro ⟨j,_,⟨hj,rfl⟩,rfl,rfl⟩
      refine ⟨?_,gen⟩
      rcases hj with ⟨rfl,hj⟩ | ⟨rfl,hj⟩
      · exact .inl ⟨rfl,hj⟩
      · exact .inr ⟨rfl,hj⟩
    · rintro ⟨⟨rfl,hj⟩ | ⟨rfl,hj⟩,rfl⟩
      · exact ⟨false,_,⟨.inl ⟨rfl,hj⟩,rfl⟩,rfl,gen⟩
      · exact ⟨true,_,⟨.inr ⟨rfl,hj⟩,rfl⟩,rfl,gen⟩
  next h =>
    rw [accepted_iff,domain_iff] at h
    simp [h]

theorem progress (w : Word) (n : Nat) : 3 ≤ n ↔ ∃ a b, (a,b) ∈ run w n := by
  constructor
  · intro h
    refine ⟨if listed w then shi else retained,_,(complete ..).mpr ⟨h,?_,rfl⟩⟩
    cases w <;> decide
  · rintro ⟨a,b,h⟩
    exact ((complete ..).mp h).1

theorem examples :
    run .prathama 3 = [(retained,.genitive nam),(shi,.genitive nam)] ∧
    run .nema 3 = [(retained,.genitive sam),(shi,.genitive sam)] := by decide

theorem controls :
    (shi,.genitive sam) ∉ run .prathama 3 ∧
    (retained,.genitive nam) ∉ run .nema 3 ∧
    run .sarva 3 = [(shi,.genitive sam)] ∧
    run .vrksa 3 = [(retained,.genitive nam)] ∧ run .nema 2 = [] := by decide

end Panini.Whole.BasisChoice
