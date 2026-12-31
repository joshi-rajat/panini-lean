import Panini.Certified.CompoundGender
import Panini.Certified.PronounScope
import Panini.Certified.VerbAlternation
import Panini.Whole.TimeWord
import Panini.Whole.Resolution

/-!
# Discourse and the masculine accusatives of idam and etad

Case is assigned upstream. The count is ordinary cardinal number, possibly
the size of a group denoted by a single referent ID. The input identifies
the mentions in the relevant context and their predications. Pointing and
the one instruction it introduces share a predication ID. A renewed use
requires a *different* predication concerning the same referent. The
ordinary row includes an isolated first citation of the demonstrative.

Scope is a principal, simplex, unaugmented pronoun in ordinary speech with
a live accusative. No compounds, internal akac, neuters, other cases, free
placement of enclitics or Vedic options. We retain the 2.4.34 instruction
for accent in the trace and write unaccented words before external sandhi.
This concerns morphological realization given the discourse analysis.

Kāśikā on the separate predications and both antecedent lexemes, with the
three accusatives of ena in the Laghu-Siddhāntakaumudī, then the ordinary
stem changes and a comparison paradigm for etad.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.34.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.102.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.109.htm
* https://www.learnsanskrit.org/guide/nominals-2/tad-etad-idam-and-adas/
-/

namespace Panini.Whole.EnaStem

open Panini.Batch Panini.Certified
open Panini.Integration.NumberCase (number? coordinate count_iff)
open B029 (Pronoun Mention Change)
open B063 (Count)

structure Input where
  lex : Pronoun
  role : PronounScope.Role
  past : List Mention
  now : Mention
  count : Nat

def Domain (x : Input) := x.role = .direct ∧ 0 < x.count

def key : Pronoun → String
  | .idam => "idam"
  | .etad => "etad"

def eligible (x : Input) := PronounScope.byGana ⟨[key x.lex],x.role⟩

theorem eligible_iff (x : Input) : eligible x = true ↔ x.role = .direct := by
  have k : key x.lex ∈ PronounScope.sarvadi := by cases x.lex <;> decide
  rw [eligible,PronounScope.exactSarvadi.iff_spec,PronounScope.memberEnd]
  constructor
  · rintro ⟨h,g,_⟩
    cases e : x.role <;> simp_all
  · intro h
    exact ⟨by simp [h],by simp [h],_,k,[],rfl⟩

inductive Reading where
  | citation | renewed
  deriving DecidableEq

def Again (x : Input) : Prop :=
  ∃ a ∈ x.past, a.refId = x.now.refId ∧ a.predId ≠ x.now.predId

def Evidence (x : Input) : Reading → Prop
  | .citation => ∀ a ∈ x.past, a.refId = x.now.refId → a.predId = x.now.predId
  | .renewed => Again x

theorem citation_iff (x : Input) : Evidence x .citation ↔ ¬ Again x := by
  simp [Evidence,Again]

theorem classified (x : Input) : ∃ r, Evidence x r := by
  by_cases h : Again x
  · exact ⟨.renewed,h⟩
  · exact ⟨.citation,(citation_iff x).mpr h⟩

def number : Count → B029.Number
  | .sg => .sg
  | .du => .du
  | .pl => .pl

def proposed (x : Input) (n : Count) :=
  CompoundGender.repeatRun .ena
    ⟨⟨x.past,x.now,some x.lex,some (.sup .acc (number n))⟩,
      CompoundGender.selectChange .ena⟩

def select (x : Input) (n : Count) : Change :=
  if proposed x n then CompoundGender.selectChange .ena
  else ⟨key x.lex,.unchanged,.unchanged⟩

theorem proposed_iff (x : Input) (n : Count) : proposed x n = true ↔ Again x := by
  simp [proposed,CompoundGender.exactEna.iff_spec,CompoundGender.repeatSpec,
    CompoundGender.renewed,CompoundGender.domain,CompoundGender.selectChange,Again]

/-! Use the current stem throughout. The general a proposal on a citation
creates two short vowels. The internal contact is resolved before testing
the dental of idam. A successful whole-stem substitution leaves no id. -/

def trial (s : String) (n : Count) : PronounChanges.MemberQuery :=
  ⟨[],⟨s,.principal,s.data.dropLast,s.data.getLast?.getD ' '⟩,
   { kind := .sup .acc n, sounds := [if n = .du then .au else .a] },
   s.data.dropLast ++ ['a']⟩

def shorten (s : String) (n : Count) :=
  let q := trial s n
  if PronounChanges.generalA q then TimeWord.merge q.result else s

theorem general_iff (s : String) (n : Count) :
    PronounChanges.generalA (trial s n) = true ↔ PronounChanges.InSeries s := by
  simp [PronounChanges.exactGeneralA.iff_spec,PronounChanges.generalASpec,
    PronounChanges.Vibhakti,PronounChanges.Result,trial]

def front : Pronoun → List Char
  | .idam => ['i','d']
  | .etad => ['e','t']

-- connects: Panini.Certified.PronounChanges | Panini.Whole.TimeWord | ordinary_short | The principal demonstrative has an internal a pair after the final edit, and 6.1.97 yields the actual input of the next stem operation.
theorem ordinary_short (p : Pronoun) (n : Count) :
    shorten (key p) n = String.mk (front p ++ ['a']) := by
  have series : PronounChanges.InSeries (key p) := by
    cases p <;> simp [PronounChanges.InSeries,key]
  have shape : (key p).data.dropLast ++ ['a'] = front p ++ ['a','a'] := by
    cases p <;> rfl
  simp only [shorten,if_pos ((general_iff (key p) n).mpr series)]
  change TimeWord.merge ((key p).data.dropLast ++ ['a']) = _
  rw [shape,TimeWord.merged]

theorem renewed_short (n : Count) : shorten "ena" n = "ena" := by
  have ne : ¬ PronounChanges.InSeries "ena" := by
    simp [PronounChanges.InSeries]
  simp only [shorten,if_neg (mt (general_iff "ena" n).mp ne)]

def slot (n : Count) : B170.Slot :=
  ⟨.acc,match n with | .sg => .sg | .du => .du | .pl => .pl⟩

def proximal (s a : String) (n : Count) : VerbAlternation.Proximal :=
  { key := s, word := a.data, inf := .sup (slot n),
    out := B170.idamNonSu (slot n).ap (slot n).initial a.data,
    ending := [(slot n).initial] }

def dental (s a : String) (n : Count) :=
  let q := proximal s a n
  if VerbAlternation.proximalRun q then String.mk q.out else a

theorem dental_iff (s a : String) (n : Count) :
    VerbAlternation.proximalRun (proximal s a n) = true ↔
      s = "idam" ∧ ∃ t, a.data = 'i' :: 'd' :: t := by
  have direct : VerbAlternation.proximalRun (proximal s a n) =
      VerbAlternation.dentalMRun (proximal s a n) := by
    cases n <;> rfl
  rw [direct,VerbAlternation.exactDentalM.iff_spec]
  constructor
  · rintro ⟨h,_,t,h₁,_⟩
    exact ⟨h,t,h₁⟩
  · rintro ⟨rfl,t,h⟩
    refine ⟨rfl,by simp [proximal],t,h,?_⟩
    simp [proximal,B170.idamNonSu,slot,B170.Slot.ap,h]

structure Trace where
  num : Count
  affix : String
  change : Change
  contracted : String
  stem : String
  deriving DecidableEq

def citation (n : Count) := Nominal.notationOf (Nominal.recorded .acc n)

def prepare (x : Input) (n : Count) : Trace :=
  let c := select x n
  let a := shorten c.base n
  ⟨n,citation n,c,a,dental c.base a n⟩

/-! Independent description of the two readings, including the low
instruction and the pre-dental form. The final vowel belongs to the
joint realization of stem and ending. -/
def basis : Pronoun → Reading → String
  | _,.renewed => "en"
  | .idam,.citation => "im"
  | .etad,.citation => "et"

def record (p : Pronoun) (r : Reading) (n : Count) : Trace :=
  match r with
  | .renewed =>
    ⟨n,B063.sup .acc n,⟨"ena",.anudatta,.unchanged⟩,"ena","ena"⟩
  | .citation =>
    ⟨n,B063.sup .acc n,⟨key p,.unchanged,.unchanged⟩,
     if p = .idam then "ida" else "eta",basis p .citation ++ "a"⟩

-- connects: Panini.Certified.CompoundGender | Panini.Certified.VerbAlternation | prepared | A distinct earlier predication supplies ena to the dental test, blocking the m of ordinary idam for every count. The accent instruction and original suffix survive.
theorem prepared (x : Input) (n : Count) (r : Reading) (hw : Evidence x r) :
    prepare x n = record x.lex r n := by
  have raw : citation n = B063.sup .acc n := (Nominal.recitations .acc n).2.1
  cases r with
  | renewed =>
    have h := (proposed_iff x n).mpr hw
    have no : ¬ VerbAlternation.proximalRun (proximal "ena" "ena" n) = true := by
      simp [dental_iff]
    simp [prepare,select,h,CompoundGender.selectChange,renewed_short,dental,no,record,raw]
  | citation =>
    have h := mt (proposed_iff x n).mp ((citation_iff x).mp hw)
    simp only [prepare,select,if_neg h,raw,ordinary_short,dental]
    cases x.lex with
    | idam =>
      rw [if_pos ((dental_iff (key .idam) (String.mk (front .idam ++ ['a'])) n).mpr
        ⟨rfl,['a'],rfl⟩)]
      cases n <;> rfl
    | etad =>
      rw [if_neg (mt (dental_iff (key .etad) (String.mk (front .etad ++ ['a'])) n).mp
        (fun q => (by decide : "etad" ≠ "idam") q.1))]
      rfl

/-! Run the *pronominal* ending selector on the resulting form, then
reuse the contact calculation on a retained am, auṭ or śas. Agreement
with the ordinary masculine contact is proved only in this one row. -/
def choices (s : String) (n : Count) :=
  ((coordinate .acc n).toList.flatMap
    (B160.rewriteSup .ordinary ⟨s.data,.pronoun,false⟩)).map
      Grammar.Paradigm.Choice.handled

def finish (s : String) (n : Count) : List String :=
  if s.data.getLast? = some 'a' then
    ((choices s n).flatMap (Grammar.Paradigm.join .acc)).map
      (fun z => String.mk s.data.dropLast ++ z)
  else []

def ending : Count → String
  | .sg => "am"
  | .du => "au"
  | .pl => "ān"

theorem kept (s : String) (n : Count) :
    choices s n = Grammar.Paradigm.choices .masc .acc n := by
  cases n <;> simp [choices,coordinate,B160.rewriteSup,B160.directEnding,
    B160.numeralPlural,Grammar.Paradigm.choices,Grammar.Paradigm.nominal]

-- connects: Panini.Batch.B160 | Panini.Whole.Resolution | finish_eq | Applying the pronominal direct rewrite to the full a stem gives the same three masculine accusative contacts, even though other pronominal cells can diverge.
theorem finish_eq (b : String) (n : Count) :
    finish (b ++ "a") n = [b ++ ending n] := by
  have data : (b ++ "a").data = b.data ++ ['a'] := rfl
  have last : (b ++ "a").data.getLast? = some 'a' := by simp [data]
  have body : String.mk (b ++ "a").data.dropLast = b := by simp [data]
  rw [finish,if_pos last,kept]
  change (Grammar.Paradigm.joined .masc .acc n).map _ = _
  rw [Nominal.table_agrees]
  simp only [List.map_cons,List.map_nil,body]
  cases n <;> rfl

def cell (x : Input) (n : Count) : List (Trace × String) :=
  let t := prepare x n
  let s := key x.lex
  if Nominal.acceptsNumber .acc x.count n &&
      Feminines.inflect ⟨.stem,s,.acc,n,s,t.affix⟩ then
    (finish t.stem t.num).map fun w => (t,w)
  else []

def run (x : Input) :=
  if eligible x then (number? x.count).toList.flatMap (cell x) else []

def form (p : Pronoun) (r : Reading) (n : Count) := basis p r ++ ending n

def Derives (x : Input) (h : Trace) (w : String) :=
  x.role = .direct ∧ ∃ n r, Nominal.Numbered x.count n ∧ Evidence x r ∧
    h = record x.lex r n ∧ w = form x.lex r n

theorem realized (x : Input) (n : Count) (r : Reading) (p : x.role = .direct)
    (k : Nominal.Numbered x.count n) (h : Evidence x r) :
    run x = [(record x.lex r n,form x.lex r n)] := by
  have c := (Nominal.column _ _).mpr k
  have a := (Nominal.number_iff .acc _ _).mpr k
  have sup : Feminines.inflect
      ⟨.stem,key x.lex,.acc,n,key x.lex,(record x.lex r n).affix⟩ = true := by
    rw [Feminines.exactSup.iff_spec]
    exact ⟨by simp [Feminines.Nominal],by cases r <;> rfl⟩
  have st : (record x.lex r n).stem = basis x.lex r ++ "a" := by
    cases r <;> cases x.lex <;> rfl
  have num : (record x.lex r n).num = n := by cases r <;> rfl
  simp [run,(eligible_iff x).mpr p,c,cell,prepared x n r h,a,sup,st,num,finish_eq,form]

-- connects: Panini.Certified.CompoundGender | Panini.Whole.Attachment | complete | Count and the nominal recitation feed the same accusative site as the predication evidence. The whole trace and fully inflected word follow in both directions.
theorem complete (x : Input) (h : Trace) (w : String) :
    (h,w) ∈ run x ↔ Derives x h w := by
  constructor
  · intro m
    by_cases p : x.role = .direct
    · cases eq : number? x.count with
      | none => simp [run,eq] at m
      | some n =>
        obtain ⟨r,q⟩ := classified x
        have k := (Nominal.column _ _).mp eq
        rw [realized x n r p k q,List.mem_singleton,Prod.mk.injEq] at m
        exact ⟨p,n,r,k,q,m⟩
    · simp [run,eligible_iff,p] at m
  · rintro ⟨p,n,r,k,q,rfl,rfl⟩
    simp [realized x n r p k q]

theorem has_column (x : Input) : 0 < x.count ↔ ∃ n, Nominal.Numbered x.count n := by
  simp only [← Nominal.column]
  have h := (count_iff x.count).1
  cases e : number? x.count with
  | none => simp [h.mp e]
  | some n =>
    have ne : x.count ≠ 0 := fun g => by rw [h.mpr g] at e; contradiction
    simp [Nat.pos_of_ne_zero ne]

theorem progress (x : Input) : Domain x ↔ ∃ t w, Derives x t w := by
  constructor
  · rintro ⟨p,d⟩
    obtain ⟨n,k⟩ := (has_column x).mp d
    obtain ⟨r,q⟩ := classified x
    exact ⟨_,_,p,n,r,k,q,rfl,rfl⟩
  · rintro ⟨_,_,p,n,_,k,_⟩
    exact ⟨p,(has_column x).mpr ⟨n,k⟩⟩

def grammar : Pass Input Trace String where
  accepts := Domain
  allows := Derives
  run := run
  checked := complete
  progress := progress

/-- One finite scan of the antecedent list, one column and a fixed chain
of total rewrites. The exact result size counts the full histories. -/
theorem size (x : Input) :
    (run x).length = if x.role = .direct ∧ 0 < x.count then 1 else 0 := by
  split
  · rename_i d
    obtain ⟨n,k⟩ := (has_column x).mp d.2
    obtain ⟨r,q⟩ := classified x
    rw [realized x n r d.1 k q]
    rfl
  · rename_i d
    have e : run x = [] := by
      apply Classical.byContradiction
      intro ne
      exact d ((grammar.productive x).mpr ne)
    simp [e]

theorem outputs (x : Input) (n : Count) (r : Reading) (p : x.role = .direct)
    (k : Nominal.Numbered x.count n) (h : Evidence x r) :
    grammar.outputs x = [form x.lex r n] := by
  change (run x).map Prod.snd = _
  rw [realized x n r p k h]
  rfl

/-- With number and discourse fixed, the two lexical choices yield
the same word exactly in the renewal context. -/
theorem convergence (x : Input) (d : Domain x) :
    grammar.outputs {x with lex := .idam} = grammar.outputs {x with lex := .etad}
      ↔ Again x := by
  obtain ⟨n,k⟩ := (has_column x).mp d.2
  obtain ⟨r,q⟩ := classified x
  rw [outputs {x with lex := .idam} n r d.1 k q,
      outputs {x with lex := .etad} n r d.1 k q]
  change [form .idam r n] = [form .etad r n] ↔ Again x
  cases r with
  | citation =>
    have ne := (citation_iff x).mp q
    exact iff_of_false (by cases n <;> decide) ne
  | renewed => exact iff_of_true rfl q

/-- No ordinary reading can supply a renewal spelling, even at another
number or with the other lexical analysis. -/
theorem contrast (x y : Input) (dx : Domain x) (dy : Domain y)
    (first : Evidence x .citation) (later : Again y) (w : String)
    (m : w ∈ grammar.outputs x) : w ∉ grammar.outputs y := by
  obtain ⟨n,k⟩ := (has_column x).mp dx.2
  obtain ⟨j,l⟩ := (has_column y).mp dy.2
  rw [outputs x n .citation dx.1 k first,List.mem_singleton] at m
  rw [outputs y j .renewed dy.1 l later,m,List.mem_singleton]
  cases x.lex <;> cases y.lex <;> cases n <;> cases j <;> decide

private def sample (p : Pronoun) (k : Nat) (past : List Mention) : Input :=
  ⟨p,.direct,past,⟨42,9⟩,k⟩

theorem controls :
    grammar.outputs (sample .idam 1 []) = ["imam"] ∧
    grammar.outputs (sample .idam 1 [⟨42,9⟩]) = ["imam"] ∧
    grammar.outputs (sample .idam 1 [⟨42,8⟩]) = ["enam"] ∧
    grammar.outputs (sample .etad 2 [⟨41,8⟩]) = ["etau"] ∧
    grammar.outputs (sample .etad 2 [⟨42,8⟩,⟨41,8⟩,⟨42,9⟩]) = ["enau"] ∧
    grammar.outputs (sample .idam 73 []) = ["imān"] ∧
    grammar.outputs (sample .etad 73 []) = ["etān"] ∧
    grammar.outputs (sample .idam 73 [⟨42,8⟩]) = ["enān"] ∧
    grammar.outputs (sample .etad 0 [⟨42,8⟩]) = [] ∧
    grammar.outputs {sample .idam 1 [⟨42,8⟩] with role := .name} = [] := by
  decide +kernel

theorem stale :
    (record .idam .citation .sg,"enam") ∉ run (sample .idam 1 [⟨42,8⟩]) ∧
    (record .etad .renewed .du,"etau") ∉ run (sample .etad 2 [⟨42,8⟩]) ∧
    (record .idam .renewed .pl,"enān") ∉ run (sample .idam 3 [⟨42,9⟩]) := by
  decide +kernel

end Panini.Whole.EnaStem
