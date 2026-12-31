import Panini.Whole.Origin
import Panini.Certified.Person
import Panini.Certified.Bases

/-!
# Person and number as constraints on a single occurrence

An occurrence has an address as well as a name. A pronoun is eligible
only at an expressed entity and role. At this stage the series is supplied,
and the text is the technical citation before replacement and marker loss.
-/

namespace Panini.Whole.Agreement
open Batch Grammar
open B018 (Ting Vacana Pada selectTing)
open Certified.Person
open Certified
open Certified.Bases (many few exactMany exactFew manySpec fewSpec cell)

def row (t : B018.Triplet) := [t.member .eka,t.member .dvi,t.member .bahu]

theorem valid_row (t : B018.Triplet) : vibhakti (row t) := by
  apply (exactVibhakti.iff_spec _).mp
  simp [triad,row,B018.classifyMember]

def Series (p : Pada) (i : Ting) :=
  match p with
  | .parasmai => parasmai (.la (.ting i))
  | .atmane => atmane (.la (.ting i))

theorem in_series (p : Pada) (h : Who) (n : Vacana) :
    Series p (selectTing p h n) := by
  cases p
  · refine (exactParasmai.iff_spec (.la (.ting (selectTing .parasmai h n)))).mp ?_
    cases h <;> cases n <;> rfl
  · refine (exactAtmane.iff_spec (.la (.ting (selectTing .atmane h n)))).mp ?_
    cases h <;> cases n <;> rfl

structure Ending where
  person : Who
  number : Vacana
  index : Ting
  citation : String
  deriving DecidableEq, Repr

def make (p : Pada) (h : Who) (n : Vacana) : Ending :=
  let i := selectTing p h n
  ⟨h,n,i,B018.tingNames.get i⟩

def Valid (p : Pada) (e : Ending) :=
  Series p e.index ∧ personSpec (e.index,e.person) ∧ verbalSpec (e.index,e.number) ∧
  vibhakti (row (.verbal p e.person)) ∧ .ting e.index ∈ row (.verbal p e.person) ∧
  AgreementEndings.assignment ⟨Origin.cell ⟨e.person,e.number⟩ p,e.citation⟩

theorem valid (p : Pada) (h : Who) (n : Vacana) : Valid p (make p h n) := by
  refine ⟨in_series _ _ _,(exactPerson.iff_spec _).mp ?_,
    (exactVerbalNumber.iff_spec _).mp ?_,valid_row _,?_,(AgreementEndings.exactTing.iff_spec _).mp ?_⟩
  · simp [personRun,make,B018.personTriplets]
  · simp [numberRun,make,B018.verbalColumns]
  · cases n <;> simp [make,row,B018.Triplet.member]
  · cases p <;> cases h <;> cases n <;> rfl

theorem identify (p : Pada) (e : Ending) (hv : Valid p e) :
    e = make p e.person e.number := by
  obtain ⟨hs,hp,hn,_,_,ha⟩ := hv
  rcases e with ⟨h,n,i,c⟩
  dsimp only at hs hp hn ha
  have per := (exactPerson.iff_spec _).mpr hp
  have num := (exactVerbalNumber.iff_spec _).mpr hn
  simp only [personRun,numberRun,beq_iff_eq] at per num
  have ser : B018.padaAt i = p := by
    cases p
    · obtain ⟨a,b,hi⟩ := hs
      rw [hi]
      cases a <;> cases b <;> rfl
    · obtain ⟨a,b,hi⟩ := hs
      rw [hi]
      cases a <;> cases b <;> rfl
  have hi := reconstruct i
  rw [ser,per,num] at hi
  subst i
  have tc := (AgreementEndings.exactTing.iff_spec _).mpr ha
  simp [AgreementEndings.assign,Origin.cell] at tc
  subst c
  cases p <;> cases h <;> cases n <;> rfl

def OrdinaryChoice (x : Position) (e : Ending) :=
  Valid x.verb.series e ∧ e.number = x.verb.count ∧
    match e.person with
    | .uttama => firstSpec (x,e.index)
    | .madhyama => secondSpec (x,e.index)
    | .prathama => thirdSpec (x,e.index)

def defaultEnding (v : Verb) := make v.series (usual v) v.count

theorem chosen (x : Position) (e : Ending) :
    OrdinaryChoice x e ↔ Ordinary x ∧ e = defaultEnding x.verb := by
  have core : OrdinaryChoice x e ↔ Valid x.verb.series e ∧ e.number = x.verb.count ∧
      Ordinary x ∧ usual x.verb = e.person ∧
      e.index = selectTing x.verb.series e.person x.verb.count := by
    unfold OrdinaryChoice
    cases e.person <;> simp only [← exactFirst.iff_spec,← exactSecond.iff_spec,
      ← exactThird.iff_spec,ordinaryRun_iff,← matches_iff]
  rw [core]
  constructor
  · rintro ⟨v,n,o,h,_⟩
    exact ⟨o,(identify _ _ v).trans (by rw [n,← h]; rfl)⟩
  · rintro ⟨o,rfl⟩
    exact ⟨valid _ _ _,rfl,o,rfl,rfl⟩

def counted (k : Nat) (p : Pada) (e : Ending) : Bool :=
  let q : Certified.Bases.Counting := ⟨.verbal p e.person,some k,.ting e.index⟩
  match e.number with
  | .bahu => many q
  | _ => few q

theorem count_iff (k : Nat) (p : Pada) (h : Who) (n : Vacana) :
    counted k p (make p h n) = true ↔ Personal.CountFits k n := by
  cases n <;> simp [counted,make,exactMany.iff_spec,exactFew.iff_spec,
    manySpec,fewSpec,cell,Personal.CountFits,selectTing,B018.Vacana.col,Fin.mk.injEq]


/-- The small controller model has a single expressed role. Copy the same
role key on the associated expression without changing its participant. -/
def alone (id : Nat) (a : Option B018.Associate) (p : Pada) (n : Vacana) : Verb :=
  ⟨[(id,0)],a.toList.map (fun u => ⟨u.stem,u.participant,0,u.presence,0⟩),p,n⟩

theorem alone_iff (id : Nat) (a : Option B018.Associate) (p : Pada) (n : Vacana) :
    usual (alone id a p n) = B018.agree id a := by
  cases a with
  | none => rfl
  | some u =>
    rcases u with ⟨s,x,r⟩
    by_cases e : x = id <;> cases s <;> simp [usual,hasStem,alone,B018.agree,e,Ne.symm]

def CertifiedChoice (x : Personal.Party) (a : Option B018.Associate)
    (p : Pada) (e : Ending) :=
  OrdinaryChoice (.single (alone x.id a p e.number)) e ∧ counted x.count p e = true

-- connects: Panini.Certified.Person | Panini.Grammar.Personal | controls | Prove the complete person, series, occurrence and citation tests for an arbitrary counted party with one possible pronoun.
-- connects: Panini.Certified.Bases | Panini.Certified.AgreementEndings | controls | Use the same tiṅ occurrence to test the raw cardinality and assignment in the marked inventory.
theorem controls (x : Personal.Party) (a : Option B018.Associate)
    (p : Pada) (e : Ending) :
    CertifiedChoice x a p e ↔
      Personal.controller x a = some ⟨e.person,e.number⟩ ∧ e = make p e.person e.number := by
  simp only [CertifiedChoice,chosen,Ordinary,Position.verb,defaultEnding,alone_iff,
    true_and,Personal.controller_iff]
  change (e = make p (B018.agree x.id a) e.number ∧ counted x.count p e = true) ↔ _
  constructor
  · rintro ⟨u,c⟩
    have h : e.person = B018.agree x.id a := congrArg Ending.person u
    rw [u] at c
    exact ⟨⟨h,(count_iff _ _ _ _).mp c⟩,by rw [h]; exact u⟩
  · rintro ⟨⟨h,c⟩,u⟩
    exact ⟨by rw [← h]; exact u,by rw [u,count_iff]; exact c⟩

def Exchange (x : Pair) (a b : Ending) :=
  teaseSpec (x,a.index,b.index) ∧ Valid x.action.series a ∧ Valid x.attendant.series b

def pair (x : Pair) :=
  if exchange x then
    (make x.action.series .madhyama x.action.count,make x.attendant.series .uttama .eka)
  else (defaultEnding x.action,defaultEnding x.attendant)

def Permitted (x : Pair) (a b : Ending) :=
  Exchange x a b ∨ (OrdinaryChoice (.quoted x) a ∧ OrdinaryChoice (.attending x) b)

theorem index_identifies {p : Pada} {e : Ending} (v : Valid p e)
    {h : Who} {n : Vacana} (hi : e.index = selectTing p h n) : e = make p h n := by
  have q := identify p e v
  rw [q] at hi
  change selectTing p e.person e.number = _ at hi
  have he := congrArg B018.personAt hi
  have ne := congrArg (fun i : Ting => B018.numberAt i.val) hi
  simp only [B018.personTriplets] at he
  simp only [B018.verbalColumns] at ne
  rwa [← he,← ne]

theorem exchange_exact (x : Pair) (a b : Ending) :
    Exchange x a b ↔ exchange x = true ∧ a = make x.action.series .madhyama x.action.count ∧
      b = make x.attendant.series .uttama .eka := by
  simp only [Exchange,← exactTeasing.iff_spec,teaseRun,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨t,u⟩,v⟩,ha,hb⟩
    exact ⟨t,index_identifies ha u,index_identifies hb v⟩
  · rintro ⟨t,rfl,rfl⟩
    exact ⟨⟨⟨t,rfl⟩,rfl⟩,valid _ _ _,valid _ _ _⟩

-- coverage: 1.4.106 | pair_iff | Teasing switches the two person slots together and forces the attendant to singular. Else both independent ordinary assignments apply.
theorem pair_iff (x : Pair) (a b : Ending) : (a,b) = pair x ↔ Permitted x a b := by
  simp only [Permitted,exchange_exact,chosen,Ordinary,Position.verb,← exchange_iff,pair]
  cases exchange x <;> simp

theorem disjoint (x : Pair) (a b : Ending) (e : Exchange x a b) :
    (∀ u, ¬OrdinaryChoice (.quoted x) u) ∧ (∀ u, ¬OrdinaryChoice (.attending x) u) := by
  have t := (exchange_iff _).mp ((exchange_exact _ _ _).mp e).1
  simp [chosen,Ordinary,t]

theorem unique (x : Pair) (a b c d : Ending)
    (h : Permitted x a b) (j : Permitted x c d) : a = c ∧ b = d :=
  Prod.mk.inj (((pair_iff _ _ _).mpr h).trans ((pair_iff _ _ _).mpr j).symm)

end Panini.Whole.Agreement
