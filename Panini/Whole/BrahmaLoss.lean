import Panini.Whole.Belonging
import Panini.Whole.Nominal
import Panini.Certified.StemEndings
import Panini.Grammar.Phonemes

/-!
# A genitive of brahman and the two nasal sites

Kāśikā ad 6.4.167 retains an before aṇ. The ordinary -man restriction
at 170 restores ṭi loss in descent. At 171 we take the split reading
of Kāśikā and Nyāsa. Outside descent the exceptional cut gives brāhma
as with garbha and astra (Nyāsa explicitly uses tasya idam). In class
descent the nasal survives, giving brāhmaṇa. The individual descent
example Nārada in the Tattvabodhinī still has brāhma.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.167.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.170.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.171.htm

Take the elected derivative branch on simplex brahman only. The caller
supplies the genitive analysis to test, the intended denotation, the
index of meanings expressed and previously covered, and any competing
suffix grants by occurrence. A general first descent or the residual
association may license aṇ. We derive bha from the surviving vowel of
this marked suffix, taking its marker analysis as fixed.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.92.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.120.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.83.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.18.htm

Descendant and Belonging stop before this lexical choice. PraiseJoin
has another lexeme configuration (mahat compound), DutyName a different
suffix and FieldUse y and kha. Here the new derivative enters the seven
ordinary non-address case rows of Nominal, with supplied case and count.
The instrumental contrast below is a prediction. The stem ṇ obstructs
the reach of r to the ending's n, while ā, h and m permit it.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm

No feminine (including the cited plant), deity reading, ranked lineage,
further derivatives, independent verification of outside grants, accent
or interword sandhi. Use IAST at the two interfaces, SLP1 inside 6.4.
-/

namespace Panini.Whole.BrahmaLoss

open Certified
open FeminineDerivations.Domain (basic basicSpec exactDefault Related)
open StemEndings (w strengthen)

inductive Use where
  | classMember | individual | embryo | weapon
  deriving DecidableEq

structure Input where
  f : FamilyNames.Frame
  referent : Use
  intended : Nat := 1
  expressed : List Nat := [1]
  prior : List RegionalDerivation.Entry := []
  grants : List (Nat × String) := []
  cas : Batch.B063.Case := .nom
  count : Nat := 1

def family (x : Input) : FamilyNames.Family := {toFrame := x.f}
def child (x : Input) := Descendant.authorized (family x)

theorem child_iff (x : Input) : child x = true ↔ FamilyNames.Descent x.f := by
  rw [child,Descendant.authorized_iff]
  simp [FamilyNames.Eligible,family]

/-- In this projection .other is a locative control. Source order and
the actual governor are preserved, even for a disconnected genitive. -/
def survey (x : Input) : Belonging.Input :=
  { f := {stem := x.f.stem,source := x.f.source,head := x.f.head,
          order := x.f.analysis,links := [(x.f.source,x.f.governor)],
          role := match x.f.role with
            | .genitive => .gen | .nominative => .nom | .other => .loc
          sense := if x.f.sense == .possession then .belonging else .other}
    intended := x.intended, expressed := x.expressed, index := x.prior }

def Ownership (x : Input) :=
  (∃ tail, x.f.analysis = x.f.source :: tail ∧ x.f.head ∈ tail) ∧
  x.f.source ≠ x.f.head ∧ x.f.role = .genitive ∧ x.f.governor = x.f.head ∧
  x.f.sense = .possession ∧ x.intended ∈ x.expressed ∧
    RegionalDerivation.Fresh x.intended x.prior

theorem ownership_iff (x : Input) (lex : x.f.stem = "brahman") :
    Belonging.opens (survey x) = true ↔ Ownership x := by
  have no : ¬Belonging.Change (survey x) := by
    intro h
    have ht := h.2.2.1
    simp [Belonging.Plough,survey,lex] at ht
  rw [Belonging.opens_iff]
  have role : (survey x).f.role = .gen ↔ x.f.role = .genitive := by
    cases e : x.f.role <;> simp [survey,e]
  have sense : (survey x).f.sense = .belonging ↔ x.f.sense = .possession := by
    cases e : x.f.sense <;> simp [survey,e]
  have link : (survey x).f.head ≠ (survey x).f.source ↔ x.f.source ≠ x.f.head :=
    ne_comm
  simp only [Belonging.Scope,no,or_false,Belonging.Association,Materials.Related,
    Materials.Support,role,sense,link]
  simp [Belonging.Anchored,Belonging.CorporateLine,Belonging.Input.group,
    survey,Ownership,eq_comm (a := x.f.head) (b := x.f.governor),
    and_assoc,and_left_comm,and_comm]

def Reading (x : Input) :=
  (FamilyNames.Descent x.f ∧ (x.referent = .classMember ∨ x.referent = .individual)) ∨
  (Ownership x ∧ (x.referent = .embryo ∨ x.referent = .weapon))

def sense (x : Input) :=
  (child x && (x.referent == .classMember || x.referent == .individual)) ||
  (Belonging.opens (survey x) && (x.referent == .embryo || x.referent == .weapon))

-- connects: Panini.Whole.Descendant | Panini.Whole.Belonging | sense_iff | A single genitive supplies either a descent relation or an expressed and still residual association.
theorem sense_iff (x : Input) (h : x.f.stem = "brahman") : sense x = true ↔ Reading x := by
  simp [sense,Reading,child_iff,ownership_iff x h]

def Unoccupied (x : Input) := ∀ k, (x.f.source,k) ∉ x.grants

def offer (x : Input) : FeminineDerivations.Domain.Formation :=
  { input := ⟨if child x then 41092 else 43120,
       ⟨x.f.source,x.f.stem,.stem,x.f.governor⟩,
       [⟨x.f.head,if child x then "apatya" else "idam",.stem,x.f.head⟩]⟩
    exceptions := x.grants, result := (x.f.source,x.f.stem,"aṇ") }

def award (x : Input) := sense x && basic (offer x)

theorem award_iff (x : Input) (h : x.f.stem = "brahman") :
    award x = true ↔ Reading x ∧ Unoccupied x := by
  rw [award,Bool.and_eq_true,sense_iff x h,exactDefault.iff_spec]
  apply and_congr_right
  intro r
  have support : x.f.head ≠ x.f.source ∧ x.f.head = x.f.governor := by
    rcases r with ⟨g,_⟩|⟨g,_⟩ <;> exact ⟨Ne.symm g.2.1,g.2.2.2.1.symm⟩
  cases d : child x <;>
    simp [basicSpec,offer,d,Related,Feminines.Nominal,support.1,← support.2,Unoccupied]

def edge (x : Input) : Bases.Edge :=
  ⟨[.b,.r,.a,.h,.m,.a,.n],if award x then
    some {family := .afterSupThroughKap (offer x).result.2.2,
          onset := .a,markers := [.«ṇ»]} else none,.bha⟩

def eligible (x : Input) := Bases.classify Bases.bha (edge x)

-- connects: Panini.Certified.FeminineDerivations | Panini.Certified.Bases | eligible_iff | The first support receives a vowel-initial taddhita only when no special suffix occupies its slot.
theorem eligible_iff (x : Input) (h : x.f.stem = "brahman") :
    eligible x = true ↔ Reading x ∧ Unoccupied x := by
  rw [eligible,Bases.exactBha.iff_spec,← award_iff x h]
  cases d : award x with
  | false => simp [Bases.bhaSpec,edge,d]
  | true =>
    refine iff_of_true ?_ rfl
    unfold Bases.bhaSpec edge
    rw [if_pos d]
    exact ⟨_,rfl,⟨.inr ⟨_,rfl⟩,rfl⟩,by change Sound.s ∉ [Sound.«ṇ»]; decide,
      .inr (by change Sound.a ∉ decode .h 14; decide),rfl⟩

def Scope (x : Input) :=
  x.f.stem = "brahman" ∧ (Reading x ∧ Unoccupied x) ∧ 0 < x.count

def accepts (x : Input) := x.f.stem == "brahman" && eligible x && decide (0 < x.count)

theorem accepts_iff (x : Input) : accepts x = true ↔ Scope x := by
  by_cases h : x.f.stem = "brahman"
  · simp [accepts,Scope,h,eligible_iff x h]
  · simp [accepts,Scope,h]

/-! Actual competition before and after applying the two readings of 171. -/

inductive Fate where
  | cut | keep
  deriving DecidableEq

def site (x : Input) (e : Fate) : StemEndings.Nominal :=
  let b := x.f.stem.toList
  {bha := eligible x,last := b,sense := if child x then .descent else .other,
   out := if e = .keep then b else b.dropLast.dropLast}

def preserve (x : Input) :=
  let q := site x .keep
  q.anKeep && StemEndings.finalPair 'a' q.stem

def provisional (x : Input) : Fate :=
  if preserve x && !StemEndings.manCut (site x .cut) then .keep else .cut

theorem contenders (x : Input) (h : Scope x) :
    preserve x = true ∧
    (StemEndings.manCut (site x .cut) = true ↔ FamilyNames.Descent x.f) := by
  have b := (eligible_iff x h.1).mpr h.2.1
  constructor
  · change (fun q : StemEndings.Nominal =>
      q.anKeep && StemEndings.finalPair 'a' q.stem) (site x .keep) = true
    rw [StemEndings.exactAn.iff_spec]
    refine ⟨⟨⟨b,rfl,rfl⟩,rfl⟩,w "brahm",?_⟩
    simp only [StemEndings.Nominal.stem,site,h.1]
    rfl
  · rw [StemEndings.exactMan.iff_spec,← child_iff]
    have m : StemEndings.ManSite (site x .cut) := by
      refine ⟨w "brah",?_,.inl ?_⟩ <;>
        simp only [StemEndings.Nominal.stem,site,h.1] <;> rfl
    have a : (site x .cut).last ≠ w "varman" := by
      simp only [site,h.1]
      decide
    simp only [m,true_and,and_true]
    cases e : child x <;> simp [site,e,b] at a ⊢
    exact a

theorem prior_iff (x : Input) (h : Scope x) (p : Fate) :
    p = provisional x ↔ (p = .cut ↔ FamilyNames.Descent x.f) := by
  obtain ⟨a,c⟩ := contenders x h
  simp only [provisional,a,← c]
  cases p <;> cases StemEndings.manCut (site x .cut) <;> decide

/-- Both candidates come from the same visible base. The first retains
the vowel and replaces n by ṇ before a. The second drops all of an. -/
def sounds (x : Input) (e : Fate) :=
  let b := strengthen (site x e).out
  match e with
  | .keep => b.dropLast ++ ['R','a']
  | .cut => b ++ ['a']

def trial (x : Input) (e : Fate) : StemEndings.ExceptionForm :=
  {bha := eligible x,base := x.f.stem.toList,suffix := .an,
   descent := child x,jati := x.referent == .classMember,out := sounds x e}

def ClassDescent (x : Input) := FamilyNames.Descent x.f ∧ x.referent = .classMember

theorem admissible (x : Input) (h : Scope x) (e : Fate) :
    StemEndings.brahma (trial x e) = true ↔ (e = .keep ↔ ClassDescent x) := by
  have b := (eligible_iff x h.1).mpr h.2.1
  have s : sounds x e = (if e = .keep then w "brAhmaRa" else w "brAhma") := by
    cases e <;> simp only [sounds,site,h.1] <;> rfl
  have n : w "brAhmaRa" ≠ w "brAhma" := by decide
  rw [StemEndings.exactBrahma.iff_spec]
  simp only [trial,b,h.1,s,ClassDescent,← child_iff]
  cases e <;> cases child x <;> cases x.referent <;> simp [w,n]

def other : Fate → Fate
  | .keep => .cut
  | .cut => .keep

def settle (x : Input) (p : Fate) :=
  if StemEndings.brahma (trial x p) then p else other p

/-- A failed first proposal has exactly one licensed repair here. -/
theorem settle_iff (x : Input) (h : Scope x) (p e : Fate) :
    e = settle x p ↔ (e = .keep ↔ ClassDescent x) := by
  by_cases c : ClassDescent x <;> cases e <;> cases p <;>
    simp [settle,admissible x h,c,other]

def gender (u : Use) : Grammar.Paradigm.Gender :=
  if u = .weapon then .neuter else .masc

def request (x : Input) (s : String) : Nominal.Request :=
  ⟨s,gender x.referent,x.cas,x.count⟩

def spell (x : Input) (e : Fate) :=
  (Grammar.Phonemes.slpToIAST? (String.mk (sounds x e))).getD ""

def lemmaOf : Fate → String
  | .cut => "brāhma"
  | .keep => "brāhmaṇa"

theorem spelling (x : Input) (h : Scope x) (e : Fate) : spell x e = lemmaOf e := by
  cases e <;> simp only [spell,sounds,site,h.1] <;> rfl

abbrev Choices := Fate × Fate

def prepare (x : Input) : List (Choices × Nominal.Request) :=
  if accepts x then
    let p := provisional x
    let e := settle x p
    [((p,e),request x (spell x e))]
  else []

def Formation (x : Input) (c : Choices) (r : Nominal.Request) :=
  Scope x ∧ (c.1 = .cut ↔ FamilyNames.Descent x.f) ∧
  (c.2 = .keep ↔ ClassDescent x) ∧ r = request x (lemmaOf c.2)

-- connects: Panini.Certified.StemEndings | Panini.Whole.Descendant | prepare_iff | The genitive reading controls the provisional man prohibition and its possible reversal before inflection.
theorem prepare_iff (x : Input) (c : Choices) (r : Nominal.Request) :
    (c,r) ∈ prepare x ↔ Formation x c r := by
  rcases c with ⟨p,e⟩
  simp only [prepare,List.mem_ite_nil_right,accepts_iff,List.mem_singleton,
    Prod.mk.injEq,Formation,and_assoc]
  apply and_congr_right
  intro h
  rw [← prior_iff x h,← settle_iff x h (provisional x),spelling x h]
  constructor
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

def derive : Pass Input Choices Nominal.Request where
  accepts := Scope
  allows := Formation
  run := prepare
  checked := prepare_iff
  progress x := by
    constructor
    · intro h
      refine ⟨(provisional x,settle x (provisional x)),_,h,?_,?_,rfl⟩
      · exact (prior_iff x h _).mp rfl
      · exact (settle_iff x h _ _).mp rfl
    · rintro ⟨_,_,h,_⟩
      exact h

theorem safe : derive.Feeds (Nominal.grammar false) := by
  rintro x ⟨_,e⟩ _ ⟨h,_,_,rfl⟩
  refine ⟨?_,h.2.2⟩
  cases e
  · exact ⟨"brāhm",(Nominal.parse_iff ..).mp rfl⟩
  · exact ⟨"brāhmaṇ",(Nominal.parse_iff ..).mp rfl⟩

abbrev Trace := Choices × Nominal.Request × Nominal.History
def grammar : Pass Input Trace String := derive.chain (Nominal.grammar false) safe

-- connects: Panini.Certified.StemEndings | Panini.Whole.Nominal | run_iff | The same lexical decision determines the complete stem supplied to ordinary case and number attachment and the final nasal scan.
theorem run_iff (x : Input) (t : Trace) (word : String) :
    (t,word) ∈ grammar.run x ↔
    Formation x t.1 t.2.1 ∧ Nominal.Licenses t.2.1 t.2.2 word :=
  grammar.checked x t word

def Word (x : Input) (word : String) :=
  Scope x ∧ ∃ e, (e = Fate.keep ↔ ClassDescent x) ∧
    ∃ u, Nominal.Licenses (request x (lemmaOf e)) u word

theorem complete (x : Input) (word : String) : word ∈ grammar.outputs x ↔ Word x word := by
  rw [grammar.realizes]
  change (∃ t : Trace, Formation x t.1 t.2.1 ∧ Nominal.Licenses t.2.1 t.2.2 word) ↔ _
  constructor
  · rintro ⟨⟨⟨_,e⟩,r,u⟩,⟨h,_,a,eq⟩,k⟩
    change r = request x (lemmaOf e) at eq
    subst r
    exact ⟨h,e,a,u,k⟩
  · rintro ⟨h,e,a,u,k⟩
    exact ⟨((provisional x,e),_,u),⟨h,(prior_iff x h _).mp rfl,a,rfl⟩,k⟩

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Scope x :=
  (grammar.productive x).symm

/-- Any reversal of the ordinary verdict is observable in the trace.
For an individual descendant the ordinary cut is already correct. -/
theorem reverses_iff {x : Input} {t : Trace} {wrd : String}
    (m : (t,wrd) ∈ grammar.run x) :
    t.1.1 ≠ t.1.2 ↔ ¬ FamilyNames.Descent x.f ∨ x.referent = .classMember := by
  obtain ⟨⟨_,a,b,_⟩,_⟩ := (run_iff ..).mp m
  generalize t.1.1 = p at *
  generalize t.1.2 = e at *
  unfold ClassDescent at b
  cases p <;> cases e <;> simp_all

/-- One first decision, a single alternative when it fails, then a
finite nominal derivation. Only singular ablative has two pause forms. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 2 := by
  by_cases h : accepts x = true
  · let p := provisional x
    let e := settle x p
    let r := request x (spell x e)
    have a : ((p,e),r) ∈ prepare x := by simp [prepare,h,p,e,r]
    have d : Nominal.Domain r := safe _ _ _ ((prepare_iff ..).mp a)
    obtain ⟨b,hb⟩ := d.1
    obtain ⟨_,_,_,n,_,hn,_⟩ := (Nominal.attachment.progress r).mp d
    simp only [grammar,Pass.chain,derive,prepare,if_pos h,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.length_map]
    change ((Nominal.grammar false).run r).length ≤ 2
    rw [Nominal.multiplicity false r b n hb hn]
    split <;> decide
  · simp [grammar,Pass.chain,derive,prepare,h]

private theorem instrument (x : Input) (c : x.cas = .instr) (n : x.count = 1) (e : Fate) :
    (Nominal.grammar false).outputs (request x (lemmaOf e)) =
      [if e = .keep then "brāhmaṇena" else "brāhmeṇa"] := by
  rw [Nominal.agreement]
  unfold request
  rw [c,n]
  cases e <;> cases gender x.referent <;> rfl

/-- The same lexical distinction that retains ṇ in the derived stem
also keeps the n of instrumental -ena dental. This criterion only uses
the initial analysis, independent of the proposed intermediate forms. -/
-- connects: Panini.Certified.StemEndings | Panini.Whole.Nominal | instrumental_iff | Loss of an makes the initial r effective at the later instrumental n, while retention blocks it.
theorem instrumental_iff (x : Input) (c : x.cas = .instr) (n : x.count = 1) (s : String) :
    s ∈ grammar.outputs x ↔ Scope x ∧
      ((ClassDescent x ∧ s = "brāhmaṇena") ∨ (¬ClassDescent x ∧ s = "brāhmeṇa")) := by
  rw [complete,Word]
  simp only [← Nominal.words false,instrument x c n,List.mem_singleton]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨e,a,rfl⟩
    cases e
    · exact .inr ⟨mt a.mpr (by decide),rfl⟩
    · exact .inl ⟨a.mp rfl,rfl⟩
  · rintro (⟨k,rfl⟩|⟨k,rfl⟩)
    · exact ⟨.keep,iff_of_true rfl k,rfl⟩
    · exact ⟨.cut,iff_of_false (by decide) k,rfl⟩

def caste : Input := {f := {stem := "brahman"},referent := .classMember}
def narada : Input := {caste with referent := .individual}
def garbha : Input := {f := {stem := "brahman",sense := .possession},referent := .embryo}
def astra : Input := {garbha with referent := .weapon}

/-- Citation words at pause, including the masculine vs neuter agreement
of the two associated objects. Additional cases below are predictions. -/
theorem witnesses :
    grammar.outputs caste = ["brāhmaṇaḥ"] ∧
    grammar.outputs narada = ["brāhmaḥ"] ∧
    grammar.outputs garbha = ["brāhmaḥ"] ∧
    grammar.outputs astra = ["brāhmam"] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem predictions :
    grammar.outputs {caste with cas := .instr} = ["brāhmaṇena"] ∧
    grammar.outputs {narada with cas := .instr} = ["brāhmeṇa"] ∧
    grammar.outputs {astra with count := 4} = ["brāhmāṇi"] ∧
    grammar.outputs {caste with cas := .gen,count := 4} = ["brāhmaṇānām"] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {astra with prior := [(1,⟨1,92⟩)]} = [] ∧
    grammar.outputs {astra with expressed := [3]} = [] ∧
    grammar.outputs {narada with f := {narada.f with role := .nominative}} = [] ∧
    grammar.outputs {caste with f := {caste.f with governor := 7}} = [] ∧
    grammar.outputs {caste with grants := [(1,"añ")]} = [] ∧
    grammar.outputs {caste with grants := [(3,"añ")]} = ["brāhmaṇaḥ"] ∧
    grammar.outputs {caste with f := {caste.f with stem := "varman"}} = [] ∧
    grammar.outputs {astra with count := 0} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.BrahmaLoss
