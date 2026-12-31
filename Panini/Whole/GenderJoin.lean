import Panini.Whole.ClassStem
import Panini.Whole.CarrierCount
import Panini.Whole.NityaMarkers
import Panini.Certified.CompoundLimits
import Panini.Certified.WordJoins

/-!
# A feminine adjective before bhāryā or a degree suffix

Take an ordinary svāṅga compound from ClassStem or an abundance predicate
from Gomati. Each realized feminine has to pass through the same new
boundary. The provenance of ī matters. A body-part ī blocks puṃvat even
in a valid bahuvrīhi. Its ā alternative takes the corresponding masculine.
Before gha, the protected multisyllabic ṅī shortens. For matup the u in
the deleted history licenses both lengths under 6.3.45.

This follows the Kāśikā and Nyāsa, taking feminine intent as already
present before degree formation. The derivation with postponed feminine
intent mentioned under 6.3.45 is outside the result. The bhāryā example
under 6.3.40 and the treatment of śreyasī under 6.3.45 motivate the two
tests. The matup combinations below exercise the general rule and are
constructed examples.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.54.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.57.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.34.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.40.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.43.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.45.htm

Scope is a documented same-sense masculine, normalized IAST, ordinary
individual use with no jāti, name, ordinal, independent k or vṛddhi
restriction, glide alternation or other competing history. Trust the
lexical decomposition of the inner compound and its analysis as an
adjective. The degree scale measures the quality of this adjective.
Only the joined reading of two nominatives with an external referent
and the gha branch of nominal degree are requested. No free phrase,
mānin, karmadhāraya, other following words, residual nadī or ūṅ.
The output keeps the two pieces separate, before other compound edits,
sandhi, outer feminine formation, inflection or pitch. In particular
bhāryā is the original key and final t has not undergone voicing.
-/

namespace Panini.Whole.GenderJoin

open Certified
open WordJoins (More)

inductive Origin where
  | bodyA | bodyI | matup
  deriving DecidableEq, Repr

structure Shape where
  base : String
  origin : Origin
  deriving DecidableEq, Repr

def Shape.fem (p : Shape) := p.base ++ (if p.origin = .bodyA then "ā" else "ī")
def Shape.male (p : Shape) := if p.origin = .matup then p.base else p.base ++ "a"

inductive Source where
  | body (s : FeminineAffixes.Stem) (bearer : Nat)
  | abundance (c : Gomati.Claim)

def Source.ref : Source → Nat
  | .body _ r => r
  | .abundance c => c.bearer

def drop (w : String) := String.mk w.toList.dropLast

def decodeBody (f : ClassStem.Form) : Shape :=
  ⟨drop f.word, if f.word.toList.getLast? == some 'ā' then .bodyA else .bodyI⟩

def bodyKind : ClassStem.Ending → Origin
  | .tap => .bodyA
  | _ => .bodyI

theorem decode {xs : List Char} {a : ClassStem.Ending} {f : ClassStem.Form}
    (h : ClassStem.Appearance xs a f) :
    decodeBody f = ⟨String.mk xs,bodyKind a⟩ := by
  cases h <;> simp [decodeBody,drop,bodyKind,List.getLast?_concat]

def core (i : Gomati.Item) :=
  i.text ++ (if i = .tree then "vat" else "mat")

def Source.male : Source → String
  | .body s _ => s.word
  | .abundance c => core c.item

def Body (s : FeminineAffixes.Stem) :=
  s.lastPart = true ∧ s.vedic = false ∧ s.name = false ∧
  s.kind = .individual ∧ More (drop s.word)

def bodyTest (s : FeminineAffixes.Stem) :=
  s.lastPart && !s.vedic && !s.name && s.kind == .individual &&
    WordJoins.anotherVowel (drop s.word)

theorem bodyTest_iff (s : FeminineAffixes.Stem) : bodyTest s ↔ Body s := by
  simp [bodyTest,Body,WordJoins.anotherVowel,More,and_assoc]

def inputs : Source → List Shape
  | .body s _ =>
      if bodyTest s then (ClassStem.grammar.outputs s).map decodeBody else []
  | .abundance c => (Gomati.words c).map fun w => ⟨drop w,.matup⟩

def From : Source → Shape → Prop
  | .body s _, p =>
    Body s ∧ ∃ xs a, s.word.toList = xs ++ ['a'] ∧ ClassStem.Licensed s a ∧
      p = ⟨String.mk xs,bodyKind a⟩
  | .abundance c, p => Gomati.Holds c ∧ p = ⟨core c.item,.matup⟩

def Supplied : Source → Prop
  | .body s _ => Body s ∧ ClassStem.Scope s
  | .abundance c => Gomati.Holds c

theorem inputs_iff (q : Source) (p : Shape) : p ∈ inputs q ↔ From q p := by
  cases q with
  | abundance c =>
    have eq (i : Gomati.Item) : drop i.expected = core i := by cases i <;> rfl
    simp [inputs,From,Gomati.exact,eq,eq_comm,and_assoc]
  | body s r =>
    by_cases b : Body s
    · simp only [From,b,true_and,inputs,(bodyTest_iff _).mpr b,if_true,
        List.mem_map,ClassStem.complete,ClassStem.Derives]
      constructor
      · rintro ⟨f,⟨xs,a,e,l,k⟩,rfl⟩
        exact ⟨xs,a,e,l,decode k⟩
      · rintro ⟨xs,a,e,l,rfl⟩
        have h := (ClassStem.appearance_iff xs a _).mpr rfl
        exact ⟨_,⟨xs,a,e,l,h⟩,decode h⟩
    · simp [inputs,bodyTest_iff,b,From]

theorem source_iff (q : Source) : Supplied q ↔ ∃ p, From q p := by
  cases q with
  | abundance c => simp [Supplied,From]
  | body s r =>
    constructor
    · rintro ⟨b,d⟩
      obtain ⟨⟨t,f⟩,h⟩ := List.exists_mem_of_ne_nil _ ((ClassStem.produces s).mpr d)
      refine ⟨decodeBody f,(inputs_iff ..).mp ?_⟩
      simp only [inputs,(bodyTest_iff s).mpr b,if_true]
      exact List.mem_map.mpr ⟨f,List.mem_map.mpr ⟨(t,f),h,rfl⟩,rfl⟩
    · rintro ⟨_,b,_,_,_,l,_⟩
      exact ⟨b,l.1⟩

theorem facts {q : Source} {p : Shape} (h : From q p) :
    p.male = q.male ∧ More p.base := by
  cases q with
  | abundance c =>
    obtain ⟨_,rfl⟩ := h
    refine ⟨rfl,?_⟩
    change More (core c.item)
    cases c.item <;> simp [More,core,Gomati.Item.text] <;> decide
  | body s r =>
    obtain ⟨b,xs,a,e,_,rfl⟩ := h
    have short : drop s.word = String.mk xs := by
      rw [drop,e,List.dropLast_concat]
    have re : String.mk xs ++ "a" = s.word := by
      change String.mk (xs ++ ['a']) = _
      rw [← e]
      rfl
    exact ⟨by cases a <;> exact re,short ▸ b.2.2.2.2⟩

/-! The occurrence record for a bahuvrīhi and the degree frame are
alternative analyses of the context. Each supplies the following site. -/

structure Spouse where
  wife : Nat
  target : Nat
  links : List (Nat × Nat × Batch.B023.Vibhakti)
  leftId : Nat := 1
  rightId : Nat := 2
  prior : Coordination.Record := []

inductive Use where
  | wife (w : Spouse)
  | degree (s : Nitya.Scale)

structure Request where
  source : Source
  use : Use
  sense : Nat
  lexicon : List (Nat × String)

def group (r : Nat) (p : Shape) (w : Spouse) : CompoundLimits.Group :=
  ⟨[(⟨w.leftId,p.fem,some .nom⟩,r),(⟨w.rightId,"bhāryā",some .nom⟩,w.wife)],
   w.target,w.links,w.prior⟩

def connect (r : Nat) (p : Shape) : Use → Bool
  | .wife w =>
    let g := group r p w
    CompoundLimits.manyToOne ⟨g,.join .bahuvrihi g.ids⟩
  | .degree s =>
    let d := Nitya.selected s.frame
    Nitya.licenses s false d && Nitya.gha d

def Related (r : Nat) : Use → Prop
  | .wife w => r = w.wife ∧ r ≠ w.target ∧
      (∃ c, (r,w.target,c) ∈ w.links ∧ c ≠ .nom) ∧
      w.leftId ≠ w.rightId ∧ Coordination.Residual w.prior [w.leftId,w.rightId]
  | .degree s => s.standard < s.rank

theorem connect_iff (r : Nat) (p : Shape) (u : Use) :
    connect r p u = true ↔ Related r u := by
  cases u with
  | degree s => simp only [connect,Nitya.route,Related,and_true]
  | wife w =>
    rw [connect,CompoundLimits.exactExternal.iff_spec]
    simp [CompoundLimits.ManyToOne,CompoundLimits.Internal,CompoundLimits.OtherCase,
      CompoundLimits.Group.ids,group,Coordination.Choice,Related,and_assoc,
      eq_comm (a := w.wife)]
    constructor
    · rintro ⟨⟨a,ne,rfl,e,k⟩,z⟩
      exact ⟨e,ne,k,z⟩
    · rintro ⟨e,ne,k,z⟩
      exact ⟨⟨r,ne,rfl,e,k⟩,z⟩

def Use.site : Use → WordJoins.Site
  | .wife _ => .member .bahuvrihi
  | .degree s =>
    .affix (if Nitya.selected s.frame = .tarap then "tarap" else "tamap")

def right : Use → String
  | .wife _ => "bhāryā"
  | .degree s => Nitya.baseText (Nitya.selected s.frame)

def Partner : Use → String → Prop
  | .wife _, t => t = "bhāryā"
  | .degree s, t =>
      (s.frame = .unmarked ∧ t = "tama") ∨
      ((s.frame = .pair ∨ s.frame = .separated) ∧ t = "tara")

theorem partner_iff (u : Use) (t : String) : Partner u t ↔ t = right u := by
  cases u with
  | wife => rfl
  | degree s =>
    have g : Nitya.gha (Nitya.selected s.frame) = true := by
      cases s.frame <;> decide
    simp only [Partner,right,(Nitya.survives g).2.2.2]
    cases s.frame <;> simp [Nitya.selected] <;> rfl

def proposal (x : Request) (p : Shape) : WordJoins.FQuery :=
  ⟨{form := p.fem, basis := x.sense, masculine := x.lexicon, site := x.use.site,
    next := match x.use with | .wife _ => "bhāryā" | .degree _ => "",
    firstRef := x.source.ref,
    nextRef := match x.use with | .wife w => w.wife | .degree _ => x.source.ref,
    nextFeminine := true}, p.male⟩

def history (x : Request) (p : Shape) : WordJoins.History :=
  {proposal := proposal x p, svanga := p.origin != .matup, out := p.fem}

def attest (x : Request) (p : Shape) := (x.sense,p.male) ∈ x.lexicon

def propose (x : Request) (p : Shape) :=
  WordJoins.masculine WordJoins.agreement (proposal x p) ||
    WordJoins.masculine WordJoins.tas (proposal x p)

open WordJoins in
theorem propose_iff (x : Request) (p : Shape) (h : Related x.source.ref x.use) :
    propose x p = true ↔ attest x p := by
  rcases x with ⟨q,u,k,l⟩
  cases u with
  | wife w =>
    have e : q.ref = w.wife := h.1
    have n : "bhāryā" ∉ Batch.B145.priyadi := by decide
    simp [propose,exactAgreement.iff_spec,exactTas.iff_spec,Agreement,Tas,Equivalent,
      proposal,Use.site,Inside,attest,e,n]
  | degree s =>
    have mem : (if Nitya.selected s.frame = .tarap then "tarap" else "tamap") ∈
        enumerated := by split <;> decide
    simp [propose,exactAgreement.iff_spec,exactTas.iff_spec,Agreement,Tas,Equivalent,
      proposal,Use.site,Inside,attest,mem]

open WordJoins in
theorem veto_iff (x : Request) (p : Shape) (h : propose x p = true) :
    veto longBody (history x p) = true ↔ p.origin = .bodyI := by
  have priorOk : Prior (history x p) := by
    rw [propose,Bool.or_eq_true,exactAgreement.iff_spec,exactTas.iff_spec] at h
    exact .inr ⟨rfl,h.imp_right Or.inl⟩
  have restore : Restored (history x p) := ⟨priorOk,rfl⟩
  have no : ¬ Manin (proposal x p).f := by
    rcases x with ⟨q,u,k,l⟩
    cases u <;> simp [Manin,proposal]
  rw [exactLongBody.iff_spec,LongBody,and_iff_right restore]
  change (p.origin != .matup) = true ∧
    (∃ xs, p.fem.toList = xs ++ ['ī']) ∧ ¬ Manin (proposal x p).f ↔ _
  rw [and_iff_left no]
  rcases p with ⟨b,o⟩
  cases o <;> simp [Shape.fem,← List.getLast?_eq_some_iff]

def nadi (w : String) :=
  Bases.submit Bases.initialNadi [.grantNadi]
    {key := w,gender := .fixedFem,propose := .grantNadi}

theorem nadiI (b : String) : nadi (b ++ "ī") = true := by
  apply (Bases.exactNadi.iff_spec _).mpr
  exact ⟨⟨⟨b.toList,.inl rfl⟩,rfl⟩,rfl⟩

def marks : Origin → List String
  | .matup => Gomati.history.map String.singleton
  | _ => []

def lengthSite (x : Request) (p : Shape) (s : String) : WordJoins.Length :=
  {base := p.base,finalSound := if p.origin = .bodyA then "ā" else "ī",
   source := if p.origin = .bodyA then .other else .ngi,site := x.use.site,
   next := (proposal x p).f.next,
   sameSense := x.lexicon.contains (x.sense,p.male),
   nadi := nadi p.fem,markers := marks p.origin,result := s}

def comparative : Use → Bool
  | .degree _ => true
  | .wife _ => false

open WordJoins in
theorem gh (x : Request) (p : Shape) (s : String) :
    Ghadi (lengthSite x p s) ↔ comparative x.use := by
  rcases x with ⟨q,u,k,l⟩
  cases u with
  | wife => simp [Ghadi,lengthSite,proposal,Use.site,Inside,comparative]
  | degree a =>
    cases a with
    | mk r t f =>
      cases f <;> simp [Ghadi,lengthSite,Use.site,Inside,comparative,Nitya.selected]

open WordJoins in
theorem short_iff (x : Request) (p : Shape) (a : attest x p) (m : More p.base) :
    ngi (lengthSite x p (p.base ++ "i")) = true ↔
      comparative x.use ∧ p.origin ≠ .bodyA := by
  rw [exactNgi.iff_spec,Ngi,gh]
  unfold attest at a
  cases o : p.origin <;> simp [lengthSite,o,List.contains_iff,m,a]

open WordJoins in
theorem choice_iff (x : Request) (p : Shape) (s : String) :
    afterUgit (lengthSite x p s) = true ↔
      comparative x.use ∧ p.origin = .matup ∧ (s = p.base ++ "ī" ∨ s = p.base ++ "i") := by
  have log : Gomati.history = ['u','p'] := Gomati.retained.2.2.2.2.1
  rw [exactUgit.iff_spec,AfterUgit,BothLengths,gh]
  cases o : p.origin <;>
    simp [Ends,lengthSite,Shape.fem,o,nadiI,marks,log,
      show String.singleton 'u' = "u" from rfl]

inductive Action where
  | replace | preserve | shorten
  deriving DecidableEq, Repr

/-- The executable order tests the special authorization of both vowel
lengths against a proposed masculine. A body-part veto instead returns
the actual feminine to the ordinary length test. -/
def actions (x : Request) (p : Shape) : List Action :=
  if connect x.source.ref p x.use && propose x p then
    let short := lengthSite x p (p.base ++ "i")
    if WordJoins.afterUgit (lengthSite x p p.fem) then
      if WordJoins.afterUgit short then [.preserve,.shorten] else [.preserve]
    else if WordJoins.veto WordJoins.longBody (history x p) then
      if WordJoins.ngi short then [.shorten] else [.preserve]
    else [.replace]
  else []

/-- Independent distribution of each edit by word class and construction. -/
def Treatment (u : Use) (k : Origin) : Action → Prop
  | .replace => k = .bodyA ∨ (k = .matup ∧ comparative u = false)
  | .preserve => (k = .bodyI ∧ comparative u = false) ∨
                 (k = .matup ∧ comparative u = true)
  | .shorten => (k = .bodyI ∨ k = .matup) ∧ comparative u = true

def Domain (x : Request) :=
  Supplied x.source ∧ Related x.source.ref x.use ∧
    (x.sense,x.source.male) ∈ x.lexicon

theorem source_ok {q : Source} {p : Shape} (h : From q p) : Supplied q :=
  (source_iff q).mpr ⟨p,h⟩

-- connects: Panini.Certified.CompoundLimits | Panini.Certified.WordJoins | actions_iff | Coreference enabling the compound also licenses puṃvat, with distinct outcomes for the two svāṅga endings and the same marked possessive.
theorem actions_iff (x : Request) (p : Shape) (f : From x.source p) (a : Action) :
    a ∈ actions x p ↔ Domain x ∧ Treatment x.use p.origin a := by
  obtain ⟨same,more⟩ := facts f
  by_cases r : Related x.source.ref x.use
  · have d : Domain x ↔ attest x p := by
      simp [Domain,source_ok f,r,attest,same]
    by_cases k : attest x p
    · have h := (propose_iff x p r).mpr k
      simp only [actions,Bool.and_eq_true,connect_iff,r,h,true_and,if_true,d,k,
        choice_iff,veto_iff x p h,short_iff x p k more]
      cases o : p.origin <;> cases e : comparative x.use <;> cases a <;>
        simp [Treatment,Shape.fem,o,e]
    · simp [actions,connect_iff,r,propose_iff x p r,k,d]
  · simp [actions,connect_iff,r,Domain]

abbrev Trace := Shape × Action
abbrev Output := String × String

def member (p : Shape) : Action → String
  | .replace => p.male
  | .preserve => p.fem
  | .shorten => p.base ++ "i"

def branch (x : Request) (p : Shape) :=
  (actions x p).map fun a => ((p,a),member p a,right x.use)

def run (x : Request) := (inputs x.source).flatMap (branch x)

def Allows (x : Request) (t : Trace) (y : Output) :=
  From x.source t.1 ∧ Domain x ∧ Treatment x.use t.1.origin t.2 ∧
    y.1 = member t.1 t.2 ∧ Partner x.use y.2

-- connects: Panini.Whole.ClassStem | Panini.Certified.WordJoins | sound_complete | The earlier compound's feminine output controls the new body-part veto and subsequent shortening on each licensed trace.
-- connects: Panini.Whole.GomatiWord | Panini.Whole.NityaMarkers | sound_complete | Use the possessive bearer and surviving matup history before the audible nominal degree suffix selected from the comparison.
theorem sound_complete (x : Request) (t : Trace) (y : Output) :
    (t,y) ∈ run x ↔ Allows x t y := by
  rcases t with ⟨p,a⟩
  rcases y with ⟨b,c⟩
  simp only [run,List.mem_flatMap,inputs_iff,branch,List.mem_map,Prod.mk.injEq,
    Allows,partner_iff]
  constructor
  · rintro ⟨q,h,j,k,⟨rfl,rfl⟩,rfl,rfl⟩
    have z := (actions_iff x q h j).mp k
    exact ⟨h,z.1,z.2,rfl,rfl⟩
  · rintro ⟨h,d,g,rfl,rfl⟩
    exact ⟨p,h,a,(actions_iff x p h a).mpr ⟨d,g⟩,⟨rfl,rfl⟩,rfl,rfl⟩

/-- Even on an input with two alternative feminine suffixes, no licensed
prefix can be stranded. The witness picks the shorter vowel when free. -/
def witness (u : Use) : Origin → Action
  | .bodyA => .replace
  | .bodyI => if comparative u then .shorten else .preserve
  | .matup => if comparative u then .shorten else .replace

theorem continues (x : Request) (d : Domain x) (p : Shape) (f : From x.source p) :
    let a := witness x.use p.origin
    ((p,a),member p a,right x.use) ∈ run x := by
  apply (sound_complete ..).mpr
  refine ⟨f,d,?_,rfl,(partner_iff ..).mpr rfl⟩
  change Treatment x.use p.origin (witness x.use p.origin)
  cases p.origin <;> cases h : comparative x.use <;> simp [witness,Treatment,h]

theorem progress (x : Request) : Domain x ↔ ∃ t y, Allows x t y := by
  constructor
  · intro h
    obtain ⟨p,f⟩ := (source_iff x.source).mp h.1
    exact ⟨_,_,(sound_complete ..).mp (continues x h p f)⟩
  · rintro ⟨_,_,_,d,_⟩
    exact d

def grammar : Pass Request Trace Output where
  accepts := Domain
  allows := Allows
  run := run
  checked := sound_complete
  progress := progress

/-- Both lengths on one and the same earlier analysis characterize a
marked possessive with a genuine degree contrast. The two body-part
outputs, when present, have different earlier analyses. -/
theorem optional_iff (x : Request) (p : Shape) :
    (((p,.preserve),p.fem,right x.use) ∈ run x ∧
     ((p,.shorten),p.base ++ "i",right x.use) ∈ run x) ↔
      From x.source p ∧ Domain x ∧ p.origin = .matup ∧ comparative x.use := by
  simp only [sound_complete,Allows,member,partner_iff,Treatment]
  cases p.origin <;> cases comparative x.use <;> simp

def width : Source → Nat
  | .body _ _ => 1
  | .abundance _ => 2

theorem inputs_bound (q : Source) : (inputs q).length * width q ≤ 2 := by
  cases q with
  | body s r =>
    rw [inputs,width,Nat.mul_one]
    split
    · simp only [Pass.outputs,List.length_map]
      exact ClassStem.bounded s
    · decide
  | abundance c =>
    by_cases k : Gomati.Holds c
    · simp [inputs,Carrier.single c k,width]
    · have e : Gomati.words c = [] := by
        exact List.eq_nil_iff_forall_not_mem.mpr fun w h => k ((Gomati.exact c w).mp h).1
      simp [inputs,e]

/-- Finite enumeration. Each incoming stem runs through one compound or
degree test, two proposals and a bounded sequence of veto and length
tests. The two possible sites of branching are mutually exclusive. -/
theorem bounded (x : Request) : (run x).length ≤ 2 := by
  have one (p : Shape) (hp : From x.source p) : (branch x p).length ≤ width x.source := by
    rw [branch,List.length_map]
    cases e : x.source with
    | body s r =>
      rw [e] at hp
      obtain ⟨_,_,a,_,_,rfl⟩ := hp
      have ne : bodyKind a ≠ .matup := by cases a <;> decide
      simp only [actions,choice_iff,ne,false_and,and_false,if_false,width]
      split
      · split
        · split <;> decide
        · decide
      · decide
    | abundance c =>
      simp only [actions,width]
      split
      · split
        · split <;> decide
        · split
          · split <;> decide
          · decide
      · decide
  have bound (ps : List Shape) (all : ∀ p ∈ ps, From x.source p) :
      (ps.flatMap (branch x)).length ≤ ps.length * width x.source := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      have h := one p (all p (by simp))
      have t := ih (fun q hq => all q (by simp [hq]))
      omega
  exact Nat.le_trans (bound _ (fun _ => (inputs_iff ..).mp)) (inputs_bound _)

namespace Examples

def wife : Spouse := {wife := 4,target := 7,links := [(4,7,.gen)]}
def more : Use := .degree ⟨4,2,.pair⟩
def hair : FeminineAffixes.Stem :=
  {word := "dīrghakeśa",first := "dīrgha",last := "keśa",
   lastPart := true,dependentLast := true,lastVowels := 2}
def longHair : Request := ⟨.body hair 4,.wife wife,1,[(1,"dīrghakeśa")]⟩
def owner : Request := ⟨.abundance (Gomati.sample .cow),.wife wife,2,[(2,"gomat")]⟩

theorem contrast :
    grammar.outputs longHair = [("dīrghakeśī","bhāryā"),("dīrghakeśa","bhāryā")] ∧
    grammar.outputs {longHair with use := more} =
      [("dīrghakeśi","tara"),("dīrghakeśa","tara")] ∧
    grammar.outputs owner = [("gomat","bhāryā")] ∧
    grammar.outputs {owner with use := more} = [("gomatī","tara"),("gomati","tara")] ∧
    grammar.outputs {owner with use := .degree ⟨4,2,.unmarked⟩} =
      [("gomatī","tama"),("gomati","tama")] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {longHair with source := .body {hair with dependentLast := false} 4} = [] ∧
    grammar.outputs {longHair with use := .wife {wife with wife := 3}} = [] ∧
    grammar.outputs {longHair with use := .wife {wife with prior := [(.tatpurusa,[1,2])]}} = [] ∧
    grammar.outputs {owner with source := .abundance {Gomati.sample .cow with bearer := 3}} = [] ∧
    grammar.outputs {owner with use := .degree ⟨2,2,.pair⟩} = [] ∧
    grammar.outputs {owner with sense := 3} = [] ∧
    grammar.outputs {owner with lexicon := [(2,"gomatī")]} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Examples
end Panini.Whole.GenderJoin
