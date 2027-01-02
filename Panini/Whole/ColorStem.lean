import Panini.Certified.FeminineDerivations
import Panini.Certified.Sandhi
import Panini.Certified.StemEndings
import Panini.Whole.Pass

/-!
# Feminine short-vowel stems, 4.1.39–46

The input is a segmented, simple IAST citation with final short a, i or u.
Reject a segment split inside an unbroken final ai or au.
The analysis supplies the accent, sense, school, register, Sanskrit cluster
analysis and contextual lexical and marker histories. The colour bit is
derived from the same sense that 4.1.42 sees. Bahu itself denotes a quality.
There is no caller-supplied alternative suffix.

Reading the Kāśikā as in FeminineAffixes, Feminines and FeminineDerivations.
The 4.1.39 option couples n with ṅīp. The 4.1.43 school restriction acts
*on* the 4.1.40 grant (Nyāsa). A named non-covering nīla can keep ṭāp
even on the living reading. The 4.1.44 option on bahu feeds the very class
that makes ṅīṣ obligatory in 4.1.46. Ordinary 4.1.45 may keep its input.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.39.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.40.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.41.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.42.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.43.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.44.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.45.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/

Scope is competition within this fragment, with 4.1.4 on a and unchanged
inflection on i/u as background. Assume no unrelated grants or special
changes, e.g. jāti, ugit, rātri under 4.1.31, or y loss. Exclude vasu,
piśaṅga and non-livelihood jānapada explicitly. Omit the kna supplement
for asita/palita. No claim of lexical attestation for arbitrary inputs.
-/

namespace Panini.Whole.ColorStem

open Certified Certified.FeminineDerivations
open FeminineAffixes (Mark Operation)
open Particular (Use)

inductive Final where
  | a | i | u
  deriving DecidableEq

def letter : Final → Char
  | .a => 'a'
  | .i => 'i'
  | .u => 'u'

structure Input where
  front : String
  vowel : Final := .a
  basis : FeminineAffixes.Basis := .pratipadika
  feminine : Bool := true
  dependent : Bool := false
  sense : Use := .other
  name : Bool := false
  accent : FeminineAffixes.Accent := .other
  eastern : Bool := false
  vedic : Bool := false
  terminal : List Feminines.Entry := []
  groups : List ClassTerms.Group := []
  quality : Bool := false
  cluster : Bool := false
  weapon : Bool := false
  river : Bool := false
  animalPart : Bool := false
  krt : Bool := false
  ktin : Bool := false

def word (x : Input) := String.mk (x.front.toList ++ [letter x.vowel])

def stem (x : Input) : FeminineAffixes.Stem :=
  { word := word x, basis := x.basis, feminine := x.feminine, dependent := x.dependent,
    colour := x.sense == .colour, name := x.name, finalAccent := x.accent,
    eastern := x.eastern, vedic := x.vedic, penultCluster := x.cluster,
    quality := x.quality || word x == "bahu", weapon := x.weapon, river := x.river,
    animalPart := x.animalPart, krt := x.krt, ktin := x.ktin }

def base (x : Input) : Feminines.Stem :=
  { word := word x, citation := word x, terminal := x.terminal,
    basis := if x.basis == .pratipadika then .stem else .other,
    gender := if x.feminine then .feminine else .masculine,
    subordinate := x.dependent, eastern := x.eastern, vedic := x.vedic, name := x.name,
    colour := x.sense == .colour, finalLow := x.accent == .low }

def Domain (x : Input) :=
  FeminineAffixes.Principal (stem x) ∧ word x ≠ "vasu" ∧ word x ≠ "piśaṅga" ∧
    (word x = "jānapada" → x.sense = .livelihood) ∧
    (x.vowel = .a ∨ x.front.toList.getLast? ≠ some 'a')

private theorem principal {x : Input} (h : Domain x) : Feminines.Principal (base x) := by
  obtain ⟨d,f,b⟩ := h.1
  change x.dependent = false at d
  change x.feminine = true at f
  change x.basis = .pratipadika at b
  simp [Feminines.Principal,Feminines.Feminine,base,d,f,b]

def admitStem (x : Input) :=
  FeminineAffixes.active (stem x) && word x != "vasu" && word x != "piśaṅga" &&
    (word x != "jānapada" || x.sense == .livelihood) &&
    (x.vowel == .a || x.front.toList.getLast? != some 'a') &&
    (x.vowel != .a || Feminines.run Feminines.regularA ⟨base x,word x,.tap⟩)

theorem admitted (x : Input) : admitStem x ↔ Domain x := by
  simp only [admitStem,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
    FeminineAffixes.active_iff,Feminines.exactTap.iff_spec]
  constructor
  · rintro ⟨⟨⟨⟨⟨p,a⟩,b⟩,c⟩,v⟩,_⟩
    exact ⟨p,a,b,(fun eq => c.resolve_left (fun ne => ne eq)),v⟩
  · intro h
    refine ⟨⟨⟨⟨⟨h.1,h.2.1⟩,h.2.2.1⟩,
      (if e : word x = "jānapada" then .inr (h.2.2.2.1 e) else .inl e)⟩,h.2.2.2.2⟩,?_⟩
    by_cases v : x.vowel = .a
    · exact .inr ⟨(principal h).1,.inr ⟨x.front.toList,by
        change (word x).toList = _
        simp [word,v,letter]⟩,rfl⟩
    · exact .inl v

/-! The semantic conditions mention no executable selector. In particular
the colour grant on śoṇa requires the Eastern school. -/

def Changed (x : Input) :=
  x.sense = .colour ∧ x.accent = .low ∧ x.vowel = .a ∧
    (∃ p, x.front.toList = p ++ ['t']) ∧ word x ≠ "asita" ∧ word x ≠ "palita"

def Hue (x : Input) :=
  x.sense = .colour ∧ x.accent = .low ∧ x.vowel = .a ∧
    x.front.toList.getLast? ≠ some 't' ∧ (word x ≠ "śoṇa" ∨ x.eastern)

def Marked (x : Input) :=
  ClassTerms.Group.gauradi ∈ x.groups ∨
    word x ≠ "daṃṣṭra" ∧ ∃ t ∈ x.terminal, 'ṣ' ∈ t.markers

def Matched (x : Input) :=
  Particular.Matches (word x) x.sense ∨
    word x = "nīla" ∧ (x.sense = .herb ∨ x.sense = .living)

def Named (x : Input) :=
  word x = "nīla" ∧ x.name ∧ x.sense ≠ .covering

def Quality (x : Input) :=
  (x.quality ∨ word x = "bahu") ∧ x.vowel = .u ∧ x.cluster = false ∧
    word x ≠ "kharu" ∧ word x ≠ "vasu"

def Must (x : Input) := Hue x ∨ Marked x ∨ (Matched x ∧ ¬ Named x)

private theorem ending (x : Input) (v : Final) :
    (∃ p, (word x).toList = p ++ [letter v]) ↔ x.vowel = v := by
  rw [← List.getLast?_eq_some_iff]
  cases e : x.vowel <;> cases v <;> simp [word,letter,e]

def changed (x : Input) := FeminineAffixes.check FeminineAffixes.colour
  ⟨stem x,.attach ((word x).dropRight 2 ++ "na") .ngip⟩

def hue (x : Input) :=
  Feminines.run Feminines.colourGrant ⟨base x,word x,.ngis⟩ &&
    !Feminines.run Feminines.red ⟨base x,word x,.tap⟩

def marked (x : Input) := ClassTerms.marked ⟨base x,x.groups,word x,.ngis⟩

def paired (x : Input) (m : Mark) :=
  Particular.paired ⟨stem x,x.sense,.attach (word x) m⟩

def quality (x : Input) := FeminineAffixes.check FeminineAffixes.qualityU
  ⟨stem x,.attach (word x) .ngis⟩

def must (x : Input) := hue x || marked x || (paired x .ngis && !paired x .tap)

private theorem changed_iff {x : Input} (h : Domain x) : changed x ↔ Changed x := by
  rw [changed,FeminineAffixes.exactColour.iff_spec]
  simp only [FeminineAffixes.colourSpec,h.1,true_and,eq_self_iff_true,true_or,and_true]
  change ((x.sense == .colour) = true ∧ x.accent = .low ∧
    (∃ p, (word x).toList = p ++ [letter .a]) ∧
    (∃ p, (word x).toList.dropLast = p ++ ['t']) ∧ _ ∧ _) ↔ _
  rw [ending,beq_iff_eq]
  have e : (word x).toList.dropLast = x.front.toList := by
    simp [word,List.dropLast_append_of_ne_nil]
  rw [e]
  simp [Changed,stem]

private theorem hue_iff {x : Input} (h : Domain x) : hue x ↔ Hue x := by
  have g : Feminines.Colour (base x) ↔ x.sense = .colour ∧ x.accent = .low ∧
      x.vowel = .a ∧ x.front.toList.getLast? ≠ some 't' := by
    rw [Feminines.Colour,and_iff_right (principal h)]
    change ((x.sense == .colour) = true ∧ (x.accent == .low) = true ∧
      (∃ p, (word x).toList = p ++ [letter .a]) ∧
      (word x).toList.dropLast.getLast? ≠ some 't') ↔ _
    rw [ending,beq_iff_eq,beq_iff_eq]
    simp [word,List.dropLast_append_of_ne_nil]
  simp only [hue,Bool.and_eq_true,← Bool.not_eq_true,Bool.not_eq_true',
    Feminines.exactColour.iff_spec,Feminines.exactRed.iff_spec,
    Feminines.colourSpec,Feminines.redSpec,Feminines.Puts,g]
  by_cases red : word x = "śoṇa" <;> cases e : x.eastern <;>
    simp [Hue,e,red,base] <;> simp [and_assoc]

private theorem marked_iff {x : Input} (h : Domain x) : marked x ↔ Marked x := by
  rw [marked,ClassTerms.exactMarked.iff_spec,ClassTerms.markedSpec,
    and_iff_right (principal h)]
  simp [base,Marked]

private theorem pairs {x : Input} (h : Domain x) :
    (paired x .ngis ↔ Matched x ∨ Named x) ∧ (paired x .tap ↔ Named x) := by
  simp only [paired,Particular.exactPairs.iff_spec,Particular.pairedSpec,h.1,true_and]
  simp [Matched,Named,stem,and_assoc]

private theorem quality_iff {x : Input} (h : Domain x) : quality x ↔ Quality x := by
  rw [quality,FeminineAffixes.exactQuality.iff_spec]
  simp only [FeminineAffixes.qualityUSpec,h.1,true_and,FeminineAffixes.Appends,
    eq_self_iff_true,true_or,and_true]
  have u : FeminineAffixes.Ends (stem x) 'u' ↔ x.vowel = .u := by
    constructor
    · rintro ⟨p,e,_⟩
      exact (ending x .u).mp ⟨p,e⟩
    · intro e
      exact ⟨x.front.toList,by simp [word,stem,e,letter],
        h.2.2.2.2.resolve_left (by simp [e])⟩
  rw [u]
  simp [Quality,stem]

private theorem must_iff {x : Input} (h : Domain x) : must x ↔ Must x := by
  simp only [must,Must,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,hue_iff h,marked_iff h,(pairs h).1,(pairs h).2]
  by_cases n : Named x <;> simp [n,or_assoc]

/-! ## Two finite passes

A route retains both parts of the operation. The changed stem cannot
take ṭāp. The ordinary background never attaches an ī suffix. -/

inductive Route where
  | nasal | longI | regular
  deriving DecidableEq, Repr

def suffix (x : Input) : Route → Mark
  | .nasal => .ngip
  | .longI => .ngis
  | .regular => if x.vowel = .a then .tap else .bare

def body (x : Input) : Route → String
  | .nasal => (word x).dropRight 2 ++ "na"
  | _ => word x

def operation (x : Input) (r : Route) := Operation.attach (body x r) (suffix x r)

def Initial (x : Input) : Route → Prop
  | .nasal => Changed x ∧ ¬ Must x
  | .longI => Must x ∨ Named x ∨ Quality x
  | .regular => ¬ Must x

def propose (x : Input) : Route → Bool
  | .nasal => changed x && !must x
  | .longI => must x || paired x .tap || quality x
  | .regular => !must x

def routes : List Route := [.nasal,.longI,.regular]

theorem exhaustive (r : Route) : r ∈ routes := by cases r <;> decide

def initial (x : Input) : List Route :=
  if admitStem x then routes.filter (propose x) else []

theorem first_iff (x : Input) (r : Route) :
    r ∈ initial x ↔ Domain x ∧ Initial x r := by
  unfold initial
  split
  · next ok =>
    have d := (admitted _).mp ok
    rw [List.mem_filter,and_iff_right (exhaustive _),and_iff_right d]
    cases r <;> simp only [Initial,propose,Bool.and_eq_true,Bool.or_eq_true,
      Bool.not_eq_true',← Bool.not_eq_true,changed_iff d,must_iff d,
      (pairs d).2,quality_iff d,or_assoc]
  · next bad => simp [show ¬ Domain x from mt (admitted x).mpr bad]

private theorem starts (x : Input) : ∃ r, Initial x r := by
  by_cases h : Must x
  · exact ⟨.longI,.inl h⟩
  · exact ⟨.regular,h⟩

structure Trial where
  x : Input
  prior : Route

def first : Pass Input Route Trial where
  accepts := Domain
  allows x r t := Domain x ∧ Initial x r ∧ t = ⟨x,r⟩
  run x := (initial x).map fun r => (r,⟨x,r⟩)
  checked := by
    intro x r t
    simp only [List.mem_map,first_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨_,⟨d,k⟩,rfl,rfl⟩
      exact ⟨d,k,rfl⟩
    · rintro ⟨d,k,rfl⟩
      exact ⟨r,⟨d,k⟩,rfl,rfl⟩
  progress := by
    intro x
    obtain ⟨r,k⟩ := starts x
    exact ⟨fun d => ⟨r,⟨x,r⟩,d,k,rfl⟩,fun ⟨_,_,d,_⟩ => d⟩

/-- The gaṇa is read on the original citation. The previous treatment
is computed from the first pass, including any paired n substitution. -/
def updating (t : Trial) : FeminineAffixes.Stem :=
  {stem t.x with prior := suffix t.x t.prior}

def ask (t : Trial) (m : Mark) : FeminineAffixes.Query :=
  ⟨updating t,.attach (word t.x) m⟩

def listed (x : Input) :=
  FeminineAffixes.Principal (stem x) ∧ FeminineAffixes.Bahvadi (stem x)

def ordinary (t : Trial) :=
  FeminineAffixes.check FeminineAffixes.bahu (ask t .ngis) &&
    FeminineAffixes.check FeminineAffixes.bahu (ask t (suffix t.x t.prior))

def forced (t : Trial) :=
  FeminineAffixes.check FeminineAffixes.vedicBahu (ask t .ngis)

private theorem ordinary_iff (t : Trial) : ordinary t ↔ listed t.x ∧ t.x.vedic = false := by
  rw [ordinary,Bool.and_eq_true,FeminineAffixes.exactBahu.iff_spec,
    FeminineAffixes.exactBahu.iff_spec]
  change ((_ ∧ t.x.vedic = false ∧ FeminineAffixes.Bahvadi (stem t.x) ∧
      (Operation.attach (word t.x) .ngis = .attach (word t.x) .ngis ∨ _)) ∧
    (_ ∧ t.x.vedic = false ∧ FeminineAffixes.Bahvadi (stem t.x) ∧
      (_ ∨ Operation.attach (word t.x) (suffix t.x t.prior) =
        .attach (word t.x) (suffix t.x t.prior)))) ↔ _
  constructor
  · rintro ⟨⟨p,v,b,_⟩,_⟩
    exact ⟨⟨p,b⟩,v⟩
  · rintro ⟨⟨p,b⟩,v⟩
    exact ⟨⟨p,v,b,.inl rfl⟩,p,v,b,.inr rfl⟩

private theorem forced_iff (t : Trial) : forced t ↔ listed t.x ∧ t.x.vedic := by
  rw [forced,FeminineAffixes.exactVedicBahu.iff_spec]
  constructor
  · rintro ⟨p,v,b,_⟩
    exact ⟨⟨p,b⟩,v⟩
  · rintro ⟨⟨p,b⟩,v⟩
    exact ⟨p,v,b,rfl⟩

inductive Reason where
  | elsewhere | keep | offer | require
  deriving DecidableEq, Repr

def Moves (t : Trial) (why : Reason) (r : Route) : Prop :=
  match why with
  | .elsewhere => ¬ listed t.x ∧ r = t.prior
  | .keep => listed t.x ∧ t.x.vedic = false ∧ r = t.prior
  | .offer => listed t.x ∧ t.x.vedic = false ∧ r = .longI
  | .require => listed t.x ∧ t.x.vedic ∧ r = .longI

def settle (t : Trial) : List (Reason × Route) :=
  if forced t then [(.require,.longI)]
  else if ordinary t then [(.offer,.longI),(.keep,t.prior)]
  else [(.elsewhere,t.prior)]

theorem settled (t : Trial) (why : Reason) (r : Route) :
    (why,r) ∈ settle t ↔ Moves t why r := by
  by_cases h : listed t.x <;> cases v : t.x.vedic <;> cases why <;>
    simp [settle,ordinary_iff,forced_iff,h,v,Moves]

def second : Pass Trial Reason Route where
  accepts _ := True
  allows := Moves
  run := settle
  checked := settled
  progress := by
    intro t
    refine iff_of_true trivial ?_
    by_cases h : listed t.x
    · cases v : t.x.vedic
      · exact ⟨.keep,t.prior,h,v,rfl⟩
      · exact ⟨.require,.longI,h,v,rfl⟩
    · exact ⟨.elsewhere,t.prior,h,rfl⟩

def grammar := first.chain second (by intro _ _ _ _; trivial)

theorem continues {x r t} (h : (r,t) ∈ first.run x) :
    ∃ why out, ((r,t,why),out) ∈ grammar.run x :=
  first.continues second (by intro _ _ _ _; trivial) h

theorem histories (x : Input) (r : Route) :
    r ∈ grammar.outputs x ↔
      Domain x ∧ ∃ p why, Initial x p ∧ Moves ⟨x,p⟩ why r := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨p,t,why⟩,⟨d,k,e⟩,j⟩
    change t = ⟨x,p⟩ at e
    subst t
    exact ⟨d,p,why,k,j⟩
  · rintro ⟨d,p,why,k,j⟩
    exact ⟨(p,⟨x,p⟩,why),⟨d,k,rfl⟩,j⟩

/-- A specification without histories. A listed citation may choose
ṅīṣ. An earlier choice survives exactly outside Vedic bahvādi. -/
def Legal (x : Input) (r : Route) :=
  Domain x ∧ ((FeminineAffixes.Bahvadi (stem x) ∧ r = .longI) ∨
    (Initial x r ∧ ¬ (FeminineAffixes.Bahvadi (stem x) ∧ x.vedic)))

-- connects: Panini.Certified.Feminines | Panini.Certified.FeminineAffixes | winners | Apply the śoṇa restriction to the colour grant and feed each surviving earlier treatment into the ordinary or Vedic bahvādi rule.
theorem winners (x : Input) (r : Route) : r ∈ grammar.outputs x ↔ Legal x r := by
  rw [histories,Legal]
  apply and_congr_right
  intro d
  constructor
  · rintro ⟨p,why,k,j⟩
    cases why with
    | elsewhere =>
      obtain ⟨n,rfl⟩ := j
      exact .inr ⟨k,fun ⟨b,_⟩ => n ⟨d.1,b⟩⟩
    | keep =>
      obtain ⟨_,v,rfl⟩ := j
      exact .inr ⟨k,fun ⟨_,a⟩ => Bool.false_ne_true (v.symm.trans a)⟩
    | offer => exact .inl ⟨j.1.2,j.2.2⟩
    | require => exact .inl ⟨j.1.2,j.2.2⟩
  · rintro (⟨b,rfl⟩ | ⟨k,n⟩)
    · obtain ⟨p,s⟩ := starts x
      cases v : x.vedic
      · exact ⟨p,.offer,s,⟨d.1,b⟩,v,rfl⟩
      · exact ⟨p,.require,s,⟨d.1,b⟩,v,rfl⟩
    · by_cases b : listed x
      · exact ⟨r,.keep,k,b,Bool.eq_false_iff.mpr (fun v => n ⟨b.2,v⟩),rfl⟩
      · exact ⟨r,.elsewhere,k,b,rfl⟩

/-! ## From the chosen treatment to a stem

The claim stops after the local vowel junction, before later changes
such as ṇatva, inflection or accent assignment. Given the visible ā
of ṭāp and ī of ṅīp/ṅīṣ, use 6.1.101 on a+ā. For the two ī affixes
assume bha status and try 6.4.148 on the terminal vowel. Only surviving
u meets ī here, yielding vī under 6.1.77. The earlier IAST prefix is
copied verbatim outside the one-sound SLP1 window used for 6.4.148.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
-/

def cut (v : Final) : StemEndings.Junction :=
  ⟨true,[],letter v,{tag := .feminineNi, taddhita := false, exposed := ['I']},[]⟩

def glide : Sandhi.Window :=
  ⟨Sandhi.basic .u,Sandhi.ii,true,[Sandhi.basic .v,Sandhi.ii]⟩

def contract : Sandhi.Window :=
  ⟨Sandhi.basic .a,Sandhi.aa,true,[Sandhi.aa]⟩

theorem elision (v : Final) : StemEndings.elideAI (cut v) ↔ v = .a ∨ v = .i := by
  rw [StemEndings.exactAI.iff_spec]
  cases v <;> simp [cut,letter]

private theorem glide_ok : Sandhi.beforeVowel Sandhi.yan glide := by
  apply (Sandhi.exactGlide.iff_spec _).mpr
  exact ⟨rfl,by decide, .u,[Sandhi.basic .v],rfl,by decide,rfl⟩

private theorem contract_ok : Sandhi.homogeneous contract := by
  apply (Sandhi.exactHomogeneous.iff_spec _).mpr
  exact ⟨rfl,Sandhi.aa,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,rfl⟩

def parts (x : Input) : Route → String × Final
  | .nasal => ((word x).dropRight 2 ++ "n",.a)
  | _ => (x.front,x.vowel)

/-- The segment on which we operate is precisely the stem selected
by the morphological operation, including n on the ṅīp branch. -/
theorem same_body (x : Input) (r : Route) :
    (parts x r).1 ++ String.mk [letter (parts x r).2] = body x r := by
  cases r
  · change ((word x).dropRight 2 ++ "n") ++ "a" = (word x).dropRight 2 ++ "na"
    rw [String.append_assoc]
    rfl
  · rfl
  · rfl

def joinI (pre : String) (v : Final) :=
  if StemEndings.elideAI (cut v) then pre ++ "ī"
  else if v == .u && Sandhi.beforeVowel Sandhi.yan glide then pre ++ "vī"
  else pre ++ String.mk [letter v,'ī']

def join (x : Input) (r : Route) : String :=
  let (pre,v) := parts x r
  match suffix x r with
  | .ngip | .ngis => joinI pre v
  | .tap => if v == .a && Sandhi.homogeneous contract then pre ++ "ā" else body x r ++ "ā"
  | _ => body x r

def Written (x : Input) (r : Route) (s : String) : Prop :=
  match r with
  | .nasal => s = (word x).dropRight 2 ++ "nī"
  | .longI => (x.vowel = .u ∧ s = x.front ++ "vī") ∨
      (x.vowel ≠ .u ∧ s = x.front ++ "ī")
  | .regular => (x.vowel = .a ∧ s = x.front ++ "ā") ∨
      (x.vowel ≠ .a ∧ s = word x)

-- connects: Panini.Certified.Sandhi | Panini.Certified.StemEndings | joined | Delete a or i before the selected ī suffix, leave u for yaṇ, and contract a only with the alternative ā.
theorem joined (x : Input) (r : Route) (s : String) : join x r = s ↔ Written x r s := by
  rw [eq_comm]
  cases r <;> cases e : x.vowel <;>
    simp [join,joinI,parts,suffix,body,e,Written,elision,contract_ok,glide_ok,
      String.append_assoc]

/-- Enumerate distinct treatments. Traces stay available via grammar.run.
Only three routes are tested, each prior branches at most twice, and
the last junction is a single total case split with no recursion. -/
def survivors (x : Input) : List Route :=
  let out := grammar.outputs x
  routes.filter fun r => out.contains r

def forms (x : Input) : List (Operation × String) :=
  (survivors x).map fun r => (operation x r,join x r)

theorem survives (x : Input) (r : Route) : r ∈ survivors x ↔ Legal x r := by
  simp only [survivors,List.mem_filter,exhaustive,true_and,List.contains_iff_mem,winners]

theorem bounded (x : Input) : (forms x).length ≤ 3 ∧ (survivors x).Nodup := by
  rw [forms,List.length_map]
  exact ⟨List.length_filter_le ..,(show routes.Nodup by decide).filter _⟩

def Attached (x : Input) (r : Route) (o : Operation) : Prop :=
  match r with
  | .nasal => o = .attach ((word x).dropRight 2 ++ "na") .ngip
  | .longI => o = .attach (word x) .ngis
  | .regular => (x.vowel = .a ∧ o = .attach (word x) .tap) ∨
      (x.vowel ≠ .a ∧ o = .attach (word x) .bare)

theorem attached (x : Input) (r : Route) (o : Operation) :
    operation x r = o ↔ Attached x r o := by
  rw [eq_comm]
  cases r <;> cases e : x.vowel <;> simp [operation,body,suffix,Attached,e]

def Derives (x : Input) (o : Operation) (s : String) :=
  ∃ r, Legal x r ∧ Attached x r o ∧ Written x r s

-- connects: Panini.Certified.FeminineDerivations | Panini.Certified.FeminineAffixes | complete | Resolve contextual ṣit or gaurādi and paired lexical senses against the earlier background and Vedic obligation, returning the coupled stem, marked suffix and local spelling.
theorem complete (x : Input) (o : Operation) (s : String) :
    (o,s) ∈ forms x ↔ Derives x o s := by
  simp only [forms,List.mem_map,survives,Prod.mk.injEq,joined,attached,Derives]

theorem progress (x : Input) : forms x ≠ [] ↔ Domain x := by
  constructor
  · intro hn
    obtain ⟨⟨o,s⟩,h⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨r,k,_⟩ := (complete ..).mp h
    exact k.1
  · intro h
    obtain ⟨t,r,k⟩ := (grammar.progress x).mp h
    exact List.ne_nil_of_mem (show (operation x r,join x r) ∈ forms x from
      List.mem_map.mpr ⟨r,(survives x r).mpr
        ((winners x r).mp ((grammar.realizes x r).mpr ⟨t,k⟩)),rfl⟩)

/-- The Vedic force suppresses every previous treatment, even when
4.1.44 independently generated a bare form on the same input. -/
theorem vedic_only {x : Input} (d : Domain x) (b : FeminineAffixes.Bahvadi (stem x))
    (v : x.vedic) (o : Operation) (s : String) :
    (o,s) ∈ forms x ↔ o = .attach (word x) .ngis ∧ Written x .longI s := by
  rw [complete]
  constructor
  · rintro ⟨r,⟨_,(⟨_,rfl⟩ | ⟨_,n⟩)⟩,e,w⟩
    · exact ⟨e,w⟩
    · exact False.elim (n ⟨b,v⟩)
  · rintro ⟨rfl,w⟩
    exact ⟨.longI,⟨d,.inl ⟨b,rfl⟩⟩,rfl,w⟩

/-! ## Worked readings and rejecting controls

All lists below are exact. The two histories yielding Vedic bahvī
converge to a single surviving marked result. -/

private def colour (pre : String) : Input :=
  {front := pre, sense := .colour, accent := .low}

theorem substitution :
    forms (colour "et") =
      [(.attach "ena" .ngip,"enī"),(.attach "eta" .tap,"etā")] ∧
    forms (colour "palit") = [(.attach "palita" .tap,"palitā")] ∧
    forms {colour "śvet" with accent := .high} = [(.attach "śveta" .tap,"śvetā")] := by
  decide

theorem restriction :
    forms (colour "śabal") = [(.attach "śabala" .ngis,"śabalī")] ∧
    forms (colour "śoṇ") = [(.attach "śoṇa" .tap,"śoṇā")] ∧
    forms {colour "śoṇ" with eastern := true} = [(.attach "śoṇa" .ngis,"śoṇī")] := by
  decide

theorem lexical :
    forms {front := "nartak", terminal := [⟨.affix,['ṣ','n']⟩]} =
      [(.attach "nartaka" .ngis,"nartakī")] ∧
    forms {front := "daṃṣṭr", terminal := [⟨.affix,['ṣ']⟩]} =
      [(.attach "daṃṣṭra" .tap,"daṃṣṭrā")] ∧
    forms {front := "gaur", groups := [.gauradi]} = [(.attach "gaura" .ngis,"gaurī")] := by
  decide

private def blue : Input := {front := "nīl",sense := .living}

theorem readings :
    forms blue = [(.attach "nīla" .ngis,"nīlī")] ∧
    forms {blue with name := true} =
      [(.attach "nīla" .ngis,"nīlī"),(.attach "nīla" .tap,"nīlā")] ∧
    forms {blue with name := true,sense := .covering} = [(.attach "nīla" .tap,"nīlā")] := by
  decide

theorem quality_forms :
    forms {front := "paṭ",vowel := .u,quality := true} =
      [(.attach "paṭu" .ngis,"paṭvī"),(.attach "paṭu" .bare,"paṭu")] ∧
    forms {front := "pāṇḍ",vowel := .u,quality := true,cluster := true} =
      [(.attach "pāṇḍu" .bare,"pāṇḍu")] := by
  decide

private def many : Input := {front := "bah",vowel := .u}
private def verse : Input := {many with vedic := true}

theorem overlap :
    initial verse = [.longI,.regular] ∧
    grammar.outputs verse = [.longI,.longI] ∧
    forms many = [(.attach "bahu" .ngis,"bahvī"),(.attach "bahu" .bare,"bahu")] ∧
    forms verse = [(.attach "bahu" .ngis,"bahvī")] := by
  decide

private def power : Input := {front := "śakt",vowel := .i,krt := true,ktin := true}

theorem qualified :
    forms power = [(.attach "śakti" .bare,"śakti")] ∧
    forms {power with weapon := true} =
      [(.attach "śakti" .ngis,"śaktī"),(.attach "śakti" .bare,"śakti")] ∧
    forms {front := "kamal"} =
      [(.attach "kamala" .ngis,"kamalī"),(.attach "kamala" .tap,"kamalā")] := by
  decide

theorem rejects :
    forms {verse with dependent := true} = [] ∧
    forms {blue with feminine := false} = [] ∧
    forms {many with basis := .ngyap} = [] ∧
    forms (colour "piśaṅg") = [] ∧
    forms {front := "vas",vowel := .u,quality := true} = [] := by
  decide

end Panini.Whole.ColorStem
