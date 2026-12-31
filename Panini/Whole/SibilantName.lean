import Panini.Whole.DueCase
import Panini.Whole.FriendStem
import Panini.Certified.SibilantLimits
import Panini.Certified.Consonants
import Panini.Grammar.Visarga

/-!
# Gaviṣṭhiraḥ and Yudhiṣṭhiraḥ

Kāśikā on saṃjñāyām (heading 2.1.44) requires the compound when the
pair as a whole is a name. At 6.3.9 and 8.3.95 the two nominatives
gaviṣṭhiraḥ and yudhiṣṭhiraḥ are cited together. Nyāsa on 6.3.9
explicitly rejects licensing aluk by first expanding go to gav. The
retention of ṅi after go is part of the special prescription itself.
For yudh the independently available consonant-final grant suffices.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.43.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.95.htm

The Bālamanoramā and Tattvabodhinī at 8.3.95 explain the specific
instruction in the face of sāt padādyoḥ. We adopt that competition
reading. The edition here numbers the initial-s restriction 8.3.111.
The following th is to the RIGHT of the winning sibilant.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.111.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.41.htm

Scope: supplied case analysis of go or substantive yudh, cardinals,
two distinct occurrences and their semantic units, lexical sthira,
masculine nominative singular at pause. The name register concerns
these particular readings. In its absence we compare an ordinary free
phrase, a prediction here, excluding other grounds of compounding.
We assume ordinary marker removal (ṅi leaves i) and no further change
of yudh before a vowel. No derivation of yudh from the root or of
sthira, alternative name traditions, accents or external changes.
The ordinary short-a ending computation is reused just for the
masculine singular ending, with the prefix held fixed until 8.3.95.
-/

namespace Panini.Whole.SibilantName

open Batch Certified
open Grammar.Visarga (iast)

inductive Basis where
  | ox | battle
  deriving DecidableEq

def Basis.key : Basis → String
  | .ox => "go"
  | .battle => "yudh"

def Basis.loc : Basis → String
  | .ox => "gavi"
  | .battle => "yudhi"

structure Input where
  base : Basis
  left : Nat
  right : Nat
  leftUnit : Nat
  rightUnit : Nat
  names : List (Nat × Nat)
  head : String := "sthira"
  row : B063.Case := .loc
  count : Nat := 1

def Domain (x : Input) :=
  x.left ≠ x.right ∧ x.leftUnit = x.rightUnit ∧ x.head = "sthira" ∧
  x.row = .loc ∧ x.count = 1

instance (x : Input) : Decidable (Domain x) := by unfold Domain; infer_instance

def Named (x : Input) := (x.left,x.right) ∈ x.names

instance (x : Input) : Decidable (Named x) := by unfold Named; infer_instance

def citation (x : Input) := Nominal.notationOf (Nominal.recorded x.row .sg)

def eligible (x : Input) :=
  x.left != x.right && x.leftUnit == x.rightUnit && x.head == "sthira" &&
    citation x == "ṅi" && Nominal.acceptsNumber x.row x.count .sg

theorem eligible_iff (x : Input) : eligible x = true ↔ Domain x := by
  have c : B063.sup x.row .sg = "ṅi" ↔ x.row = .loc := by cases x.row <;> decide
  simp [eligible,Domain,citation,(Nominal.recitations x.row .sg).2.1,c,
    Nominal.number_iff,Nominal.Numbered,and_assoc]

/-- Reuse the general formation test of DueCase only. The administrative
fields and the gender placeholder are never read by DueCase.form. -/
def pair (x : Input) : DueCase.Input :=
  {left := ⟨x.base.key,.masc,x.row,x.count⟩,initial := 's',rest := "thira",
   basis := x.left,payment := x.right,leftUnit := x.leftUnit,rightUnit := x.rightUnit,
   names := x.names,region := 0,eastern := [],crownShare := false,protection := false}

def joined (x : Input) :=
  DueCase.form (pair x) ⟨x.base.key,.masc,x.row,.sg,citation x⟩ (.tatpurusa .left .right)

theorem joined_iff (x : Input) (h : Domain x) : joined x = true ↔ Named x := by
  rw [joined,DueCase.form_iff]
  simp [pair,DueCase.Named,Named,h.2.1,h.2.2.2.1]

/-- A prospective retained form. No decision about keeping its
ending has yet been made. -/
def trial (x : Input) : List String :=
  match x.base with
  | .ox => FriendStem.words ⟨.ox,x.row,x.count,false⟩
  | .battle => (FriendStem.parse (citation x)).toList.map fun e =>
      x.base.key ++ FriendStem.spell [e.body]

theorem trial_eq (x : Input) (h : Domain x) : trial x = [x.base.loc] := by
  have c := h.2.2.2.1
  have n := h.2.2.2.2
  cases k : x.base with
  | battle =>
    simp only [trial,k,citation,c]
    rfl
  | ox =>
    let i : FriendStem.Input := ⟨.ox,.loc,1,false⟩
    have a : FriendStem.Domain i := .inr ⟨rfl,.inr ⟨.inr (.inr rfl),rfl⟩⟩
    have m := (FriendStem.complete i _).mpr ⟨a,rfl⟩
    have b : (FriendStem.run i).length ≤ 1 := by
      unfold FriendStem.run Pass.outputs
      rw [List.length_map]
      exact FriendStem.bound i
    have one : FriendStem.run i = [FriendStem.form i] := by
      cases eq : FriendStem.run i with
      | nil => rw [eq] at m; contradiction
      | cons p ps =>
        rw [eq] at b m
        cases ps with
        | nil => rw [List.mem_singleton] at m; rw [m]
        | cons => simp at b
    simp only [trial,k,c,n]
    change (FriendStem.run i).map FriendStem.spell = _
    rw [one]
    rfl

/-- The left of the window ends in the i of a retained locative.
The spelling and the lexical key are checked separately by firm. -/
def window (sib : Sound) : Retroflexion.Site :=
  let l := [Retroflexion.lit .i]
  let r := [Retroflexion.lit .th,Retroflexion.lit .i,Retroflexion.lit .r,
    Retroflexion.lit .a]
  {before := l,after := r,out := l ++ Retroflexion.lit sib :: r}

structure Edge where
  base : Basis
  compound : Bool
  ending : Option String
  left : String
  deriving DecidableEq

def proposal (e : Edge) : SibilantLimits.Locative :=
  {members := {first := e.base.key,second := "sthira",compound := e.compound,
               site := window .«ṣ»,lastOfFirst := Retroflexion.lit .i},
   seventhSingular := e.ending == some "ṅi",name := e.compound,firstOut := e.left}

def special (e : Edge) := SibilantLimits.firm (proposal e)

theorem special_iff (e : Edge) :
    special e = true ↔ e.compound = true ∧ e.ending = some "ṅi" ∧ e.left = e.base.loc := by
  rw [special,SibilantLimits.exactFirm.iff_spec]
  cases k : e.base <;>
    simp [SibilantLimits.FirmSpec,Retroflexion.Input,Retroflexion.Joined,
      Retroflexion.Adjacent,Retroflexion.Result,proposal,window,k,Basis.key,Basis.loc] <;>
    exact fun a _ _ => a

def aluk (b : Basis) (a : String) : CaseRetention.Query :=
  {f := {left := {key := b.key},right := {key := "sthira"},usage := .name},
   row := .loc,number := .sg,out := some a}

def general (b : Basis) (a : String) :=
  Retention.heading 9 && CaseRetention.locative (fun f => f.usage.isName)
    .preserve (aluk b a)

theorem regular_iff (b : Basis) :
    general b "ṅi" = true ↔ b = .battle := by
  rw [general,Bool.and_eq_true,Retention.scope,CaseRetention.exactDesignation.iff_spec]
  constructor
  · rintro ⟨_,⟨_,c,⟨xs,h⟩,v⟩,_⟩
    cases b with
    | battle => rfl
    | ox =>
      have u := List.getLast?_eq_some_iff.mpr ⟨xs,h⟩
      change some 'o' = some c at u
      cases u
      exact absurd v (by decide)
  · rintro rfl
    exact ⟨by decide,⟨⟨rfl,_,rfl⟩,'h',⟨"yud".toList,rfl⟩,.inr (by decide)⟩,
      by simp [CaseRetention.Named,aluk],_,rfl,(B063.readSupIff ..).mpr rfl⟩

inductive Ground where
  | external | standard | fixed | deleted
  deriving DecidableEq

def route (b : Basis) (j : Bool) (a w : String) : Ground :=
  if KeptCase.deletion .sg (if j then .pratipadika else .external) then
    if general b a then .standard
    else if b == .ox && special ⟨b,j,some a,w⟩ then .fixed
    else .deleted
  else .external

def credit (b : Basis) (j : Bool) :=
  if j then (if b = .battle then Ground.standard else .fixed) else .external

/-- With general deletion live, a correct gavi witness is essential for
go. A bare go or even the prospective intermediate gav cannot save ṅi. -/
-- connects: Panini.Certified.CaseRetention | Panini.Certified.SibilantLimits | priority | The citation stem determines ordinary retention, while only the exceptional lexical prescription can save the case after go.
theorem priority (b : Basis) (j : Bool) (w : String) :
    route b j "ṅi" w =
      if j = true ∧ b = .ox ∧ w ≠ "gavi" then .deleted else credit b j := by
  cases j <;> cases b <;>
    simp [route,KeptCase.deletion_iff,regular_iff,special_iff,Basis.loc,credit]

def pack (b : Basis) (j : Bool) (a w : String) : Ground × Edge :=
  let g := route b j a w
  (g,if g == .deleted then ⟨b,j,none,b.key⟩ else ⟨b,j,some a,w⟩)

def prepare (x : Input) : List (Ground × Edge) :=
  if eligible x then (trial x).map (pack x.base (joined x) (citation x)) else []

def retained (b : Basis) (j : Bool) : Edge := ⟨b,j,some "ṅi",b.loc⟩

def usage (x : Input) : Bool := decide (Named x)

-- connects: Panini.Whole.FriendStem | Panini.Whole.DueCase | prepare_eq | Feed the live oblique into the retention contest only after deciding whether this exact pair forms a name.
theorem prepare_eq (x : Input) :
    prepare x = if Domain x then
      [(credit x.base (usage x),retained x.base (usage x))] else [] := by
  by_cases h : Domain x
  · have j : joined x = usage x := by
      rw [Bool.eq_iff_iff,joined_iff x h,usage,decide_eq_true_eq]
    have c : citation x = "ṅi" := by rw [citation,h.2.2.2.1]; rfl
    rw [prepare,if_pos ((eligible_iff _).mpr h),trial_eq x h,j,c,if_pos h,
      List.map_cons,List.map_nil,pack,priority]
    cases x.base <;> cases usage x <;> rfl
  · simp [prepare,eligible_iff,h]

/-- The second member starts a pada even when the first member has
retained its own ending in a name. Limit the ordinary initial-s veto to
its own force by giving the specific lexical instruction precedence. -/
def protectS := SibilantLimits.initialS
  {site := window .s,part := .other,padaIndex := 0}

theorem protected_onset : protectS = true :=
  (SibilantLimits.exactInitialS.iff_spec _).mpr ⟨⟨rfl,rfl,rfl⟩,.inr rfl,rfl⟩

def first (e : Edge) : Option Sound :=
  if special e then some .«ṣ» else if protectS then some .s else none

def second (sib : Sound) : Sound :=
  if Consonants.runRetro ⟨.th,sib,true,.internal,false,.«ṭh»⟩ then .«ṭh» else .th

def contact (e : Edge) : Option (Sound × Sound) := (first e).map fun sib => (sib,second sib)

theorem after_sharp : second .«ṣ» = .«ṭh» := by
  unfold second
  apply if_pos
  apply (Consonants.exactRetroflex.iff_spec _).mpr
  refine ⟨by decide,by decide,?_,by unfold Consonants.matchesRow; decide⟩
  rintro (⟨_,h,_⟩ | ⟨_,h,_⟩) <;> cases h

theorem after_dental : second .s = .th := by
  unfold second
  apply if_neg
  intro a
  exact absurd ((Consonants.exactRetroflex.iff_spec _).mp a).2.1 (by decide)

def cluster (j : Bool) : Sound × Sound := if j then (.«ṣ»,.«ṭh») else (.s,.th)

-- connects: Panini.Certified.SibilantLimits | Panini.Certified.Consonants | contact_eq | Only the winning sibilant can license a following retroflex aspirate within sthira.
theorem contact_eq (e : Edge) :
    contact e = some (if e.compound = true ∧ e.ending = some "ṅi" ∧
      e.left = e.base.loc then (.«ṣ»,.«ṭh») else (.s,.th)) := by
  simp only [contact,first,protected_onset,if_true,special_iff]
  split <;> simp [after_sharp,after_dental]

def preStem (e : Edge) := if e.compound then e.left ++ "sthira" else "sthira"

def outer (e : Edge) :=
  (Nominal.grammar false).outputs ⟨preStem e,.masc,.nom,1⟩

theorem outer_eq (b : Basis) (j : Bool) :
    outer (retained b j) = [preStem (retained b j) ++ "ḥ"] := by
  rw [outer,Nominal.agreement]
  cases b <;> cases j <;> rfl

/-- Replace just the three IAST letters sth, preserving the rest of
the independently inflected nominative including the pause ending. -/
def write (e : Edge) (c : Sound × Sound) (word : String) : String :=
  let n := if e.compound then e.left.data.length else 0
  let before := if e.compound then String.mk (word.data.take n) else e.left ++ " "
  before ++ iast c.1 ++ iast c.2 ++ String.mk (word.data.drop (n + 3))

abbrev Trace := Ground × Edge × Sound × Sound

def finish (p : Ground × Edge) : List (Trace × String) :=
  (outer p.2).flatMap fun w =>
    (contact p.2).toList.map fun c => ((p.1,p.2,c),write p.2 c w)

def spelling (b : Basis) (j : Bool) :=
  b.loc ++ if j then "ṣṭhiraḥ" else " sthiraḥ"

def history (b : Basis) (j : Bool) : Trace := (credit b j,retained b j,cluster j)

-- connects: Panini.Whole.Nominal | Panini.Certified.Consonants | finish_eq | Preserve the nominative tail while applying the two consecutive contact edits to the formed word.
theorem finish_eq (b : Basis) (j : Bool) :
    finish (credit b j,retained b j) = [(history b j,spelling b j)] := by
  simp only [finish,outer_eq,contact_eq]
  cases b <;> cases j <;> rfl

def run (x : Input) := (prepare x).flatMap finish

theorem run_eq (x : Input) :
    run x = if Domain x then [(history x.base (usage x),spelling x.base (usage x))] else [] := by
  rw [run,prepare_eq]
  split
  · rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,finish_eq]
  · rfl

/-- The criterion uses only the input analysis, ordinary case forms,
the supplied register of names and observable final strings. -/
def Reading (x : Input) (w : String) :=
  Domain x ∧ ((Named x ∧ w = x.base.loc ++ "ṣṭhiraḥ") ∨
    (¬ Named x ∧ w = x.base.loc ++ " sthiraḥ"))

def Path (x : Input) (t : Trace) (w : String) :=
  Reading x w ∧
    ((Named x ∧ t = history x.base true) ∨ (¬ Named x ∧ t = history x.base false))

theorem trace_iff (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Path x t w := by
  rw [run_eq]
  by_cases d : Domain x <;> by_cases h : Named x <;>
    simp [Path,Reading,d,usage,h,spelling,and_comm]

theorem progress (x : Input) (h : Domain x) :
    run x = [(history x.base (usage x),spelling x.base (usage x))] := by
  rw [run_eq,if_pos h]

def grammar : Pass Input Trace String where
  accepts := Domain
  run := run
  allows := Path
  checked := trace_iff
  progress := by
    intro x
    constructor
    · intro h
      exact ⟨_,_,(trace_iff x _ _).mp (by rw [progress x h]; exact List.mem_singleton.mpr rfl)⟩
    · rintro ⟨_,_,r,_⟩
      exact r.1

-- connects: Panini.Whole.DueCase | Panini.Certified.SibilantLimits | sound_complete | The conventional name of the whole qualifies a live locative for the exceptional cluster, excluding the free expression.
theorem sound_complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Reading x w := by
  rw [grammar.realizes]
  change (∃ t, Path x t w) ↔ _
  constructor
  · rintro ⟨_,h,_⟩
    exact h
  · intro h
    rcases h.2 with ⟨p,_⟩ | ⟨n,_⟩
    · exact ⟨_,h,.inl ⟨p,rfl⟩⟩
    · exact ⟨_,h,.inr ⟨n,rfl⟩⟩

theorem continues (x : Input) (p : Ground × Edge) (m : p ∈ prepare x) :
    ∃ c w, ((p.1,p.2,c),w) ∈ run x := by
  rw [prepare_eq] at m
  split at m
  · rename_i d
    rw [List.mem_singleton] at m
    subst p
    exact ⟨cluster (usage x),_,by rw [progress x d]; exact List.mem_singleton.mpr rfl⟩
  · contradiction

/-- One finite register scan and bounded case computations. Neither
the proposal check nor the two sound edits ever restart formation. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 1 := by
  change (run x).length ≤ 1
  rw [run_eq]
  split <;> simp

def sample (b : Basis) : Input :=
  {base := b,left := 1,right := 4,leftUnit := 6,rightUnit := 6,names := [(1,4)]}

theorem attested :
    grammar.outputs (sample .ox) = ["gaviṣṭhiraḥ"] ∧
    grammar.outputs (sample .battle) = ["yudhiṣṭhiraḥ"] := by
  change (run _).map Prod.snd = _ ∧ (run _).map Prod.snd = _
  rw [run_eq,run_eq]
  decide

theorem predictions :
    grammar.outputs {sample .ox with names := [(4,1)]} = ["gavi sthiraḥ"] ∧
    grammar.outputs {sample .battle with names := []} = ["yudhi sthiraḥ"] := by
  change (run _).map Prod.snd = _ ∧ (run _).map Prod.snd = _
  rw [run_eq,run_eq]
  decide

/-- Assimilating th against the stale dental onset leaves *ṣth.
The right spelling and the failed one preserve exactly the same tail. -/
theorem order_matters (b : Basis) :
    let e := retained b true
    let early := write e (.«ṣ»,second .s) (preStem e ++ "ḥ")
    early = b.loc ++ "ṣthiraḥ" ∧ early ∉ grammar.outputs (sample b) := by
  intro e early
  rw [sound_complete]
  unfold early e
  rw [after_dental]
  cases b <;> simp [Reading,Named,sample,write,retained,preStem,Basis.loc,iast] <;> decide

theorem controls :
    route .ox true "ṅi" "gav" = .deleted ∧
    route .ox true "ṅi" "go" = .deleted ∧
    contact ⟨.battle,true,none,"yudhi"⟩ = some (.s,.th) ∧
    "gaviṣthiraḥ" ∉ grammar.outputs (sample .ox) ∧
    "yudhi ṣṭhiraḥ" ∉ grammar.outputs {sample .battle with names := []} ∧
    run {sample .battle with count := 2} = [] ∧
    run {sample .ox with row := .gen} = [] ∧
    run {sample .ox with rightUnit := 5} = [] ∧
    run {sample .ox with head := "sthāna"} = [] := by
  rw [attested.1,predictions.2,run_eq,run_eq,run_eq,run_eq]
  simp only [if_neg (show ¬Domain {sample .battle with count := 2} by decide),
    if_neg (show ¬Domain {sample .ox with row := .gen} by decide),
    if_neg (show ¬Domain {sample .ox with rightUnit := 5} by decide),
    if_neg (show ¬Domain {sample .ox with head := "sthāna"} by decide),and_true]
  decide

end Panini.Whole.SibilantName
