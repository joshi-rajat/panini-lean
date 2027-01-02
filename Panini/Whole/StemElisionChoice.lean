import Panini.Certified.StemChanges
import Panini.Certified.StemElisions
import Panini.Certified.Retention
import Panini.Certified.StemEndings
import Panini.Certified.FinalConsonants
import Panini.Whole.VasuLoss

/-!
# Stem alternatives at a visible suffix boundary

These are local windows in the domain of 6.4. The lexical entry, current
segmentation, register, preverbs, preceding member relation and suffix
identities are analyzed inputs. As in Certified.StemElisions use SLP1,
in particular N for ṅ and U for ū. Each verbal search returns just the
changes available from the indicated family. There is no implicit
unchanged fallback. Results include an unchanged stem only where a
rule actually licenses it. The hlād search also realizes direct niṣṭhā
contact. No other grade, tripādī, pitch or external contact is computed.
The visible context under 6.4.22 is supplied.

For the marker-sensitive searches, suffix spelling is after it deletion.
The input marks include designations other than the apit assignment
of 1.2.4. Compute that assignment here. In the penultimate search, keep
ṇi as the grammatical neighbor even where its exponent has disappeared.
Read 93 as a second choice on the result of 92. Other penultimate rules
are independent grounds at the supplied stage, without serially applying
one such edit to the result of another. In particular no priority between
hypothetically conflicting lexical analyses is asserted.

The nominal search uses the five nonneuter cells of Whole.VasuLoss for
their audible onset and strong designation, or a separate aṇ boundary.
It stops before ṣatva of us, vowel contact to the left of ūh, vṛddhi
in derivatives, and other operations outside the displayed choices.

Kāśikā and Nyāsa, with the local readings of StemElisions and StemChanges
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.85.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.93.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.97.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.98.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.110.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.135.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.141.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
-/

namespace Panini.Whole.StemElisionChoice
open Certified StemElisions

/-! A stronger grant is tested against all possible outputs before
falling through. Thus a rejected proposal cannot expose a weaker rule. -/

def prefer (xs ys : List Text) := if xs.isEmpty then ys else xs

def Preferred (P Q : Text → Prop) (z : Text) := P z ∨ ((¬ ∃ t, P t) ∧ Q z)

theorem prefer_iff {xs ys : List Text} {P Q : Text → Prop}
    (p : ∀ t, t ∈ xs ↔ P t) (q : ∀ t, t ∈ ys ↔ Q t) (z : Text) :
    z ∈ prefer xs ys ↔ Preferred P Q z := by
  simp only [Preferred,← p,← q]
  cases xs with
  | nil => simp [prefer]
  | cons x xs =>
    have h : ∃ t, t ∈ x :: xs := ⟨x,List.mem_cons_self⟩
    simp only [prefer,List.isEmpty_cons,Bool.false_eq_true,if_false,h,not_true,
      false_and,or_false]

theorem search_iff {xs : List Text} {f : Text → Bool} {P : Text → Prop}
    (test : ∀ t, f t = true ↔ P t) (all : ∀ t, P t → t ∈ xs) (z : Text) :
    z ∈ xs.filter f ↔ P z := by
  rw [List.mem_filter,test,and_iff_right_of_imp (all z)]

/-! ## Expansion versus yaṇ

The general 6.4.77 comparison here is for hu and śnu only. For nominal
bhū and sudhī we start in the domain tested by 85. Varṣābhū has its
own source key. A luṅ or liṭ ending on verbal bhū calls for vuk.
-/

structure Edge where
  left : Text
  last : Char
  source : Source
  link : Relation := .simple
  vedic : Bool := false
  following : Affix

def glide (x : Edge) (z : Text) : Glide :=
  ⟨x.left,x.last,x.source,x.link,x.following,x.vedic,z⟩

def extend (x : Edge) (z : Text) : StemChanges.Simple :=
  {left := x.left,last := x.last,out := z,
   following := {tag := .other,sounds := x.following.sounds,marks := x.following.marks},
   source := if x.source = .snu then .snu else .root}

def changes (x : Edge) (z : Text) :=
  let q := glide x z
  rainy q || both q || verbal q || vuk q

def Changes (x : Edge) (z : Text) :=
  let q := glide x z
  Rainy q ∨ Both q ∨ Verbal q ∨ Vuk q

def earlier (x : Edge) (z : Text) :=
  pair false (glide x z) ||
    ((x.source == .hu || x.source == .snu) && StemChanges.extended (extend x z))

def Earlier (x : Edge) (z : Text) :=
  Block (glide x z) ∨
    ((x.source = .hu ∨ x.source = .snu) ∧ StemChanges.Extended (extend x z))

def tails (x : Edge) :=
  List.insert (x.left ++ [x.last,'v'])
    [x.left ++ ['v'],x.left ++ ['y'],x.left ++ ['u','v'],x.left ++ ['i','y']]

def glides (x : Edge) :=
  prefer ((tails x).filter (changes x)) ((tails x).filter (earlier x))

-- connects: Panini.Certified.StemChanges | Panini.Certified.StemElisions | glide_iff | The current suffix and cluster permit a shorter v to displace uv at hu or śnu while Vedic nominal usage reopens both forms.
theorem glide_iff (x : Edge) (z : Text) :
    z ∈ glides x ↔ Preferred (Changes x) (Earlier x) z := by
  apply prefer_iff
  · apply search_iff
    · intro t
      simp only [changes,Bool.or_eq_true,exactRainy.iff_spec,exactBoth.iff_spec,
        exactVerbal.iff_spec,exactVuk.iff_spec,Changes,or_assoc]
    · intro t h
      simp only [tails,List.mem_insert_iff,List.mem_cons,List.not_mem_nil,or_false]
      apply Classical.byContradiction
      intro n
      simp only [not_or] at n
      simp only [Changes,Rainy,Both,Verbal,Vuk,glide,n.1,n.2.1,n.2.2.1,n.2.2.2.1,n.2.2.2.2,
        and_false,or_false] at h
  · apply search_iff
    · intro t
      simp only [earlier,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
        exactBlock.iff_spec,StemChanges.exactExtended.iff_spec,Earlier]
    · intro t h
      simp only [tails,List.mem_insert_iff,List.mem_cons,List.not_mem_nil,or_false]
      apply Classical.byContradiction
      intro n
      simp only [not_or] at n
      simp only [Earlier,Block,glide,StemChanges.Extended,extend,n.2.2.2.1,n.2.2.2.2,
        and_false,or_false] at h

/-! ## Effective markers

Only p and membership in the sārvadhātuka class are observed by 1.2.4.
Keep all the other markers on the suffix passed to the stem operation.
-/

def request (a : Affix) : Retention.Request :=
  {left := [],suffix := .other,front := .absent,result := .asNg,
   markers := if a.marks.contains 'p' then [.p] else [],
   classes := if a.series = .sarva then [.sarvadhatuka] else []}

def assign (a : Affix) := {a with marks := 'N' :: a.marks}

def effective (a : Affix) := if Retention.fromClass (request a) then assign a else a

def Apit (a : Affix) := a.series = .sarva ∧ 'p' ∉ a.marks
def Effective (a b : Affix) :=
  (Apit a ∧ b = assign a) ∨ (¬Apit a ∧ b = a)

theorem assign_iff (a : Affix) : Retention.fromClass (request a) = true ↔ Apit a := by
  rw [Retention.exactClass.iff_spec]
  by_cases h : 'p' ∈ a.marks <;> by_cases s : a.series = .sarva <;>
    simp [Retention.classSpec,request,h,s,Apit]

theorem effective_iff (a b : Affix) : Effective a b ↔ b = effective a := by
  by_cases h : Apit a <;> simp [Effective,effective,assign_iff,h]

def Licensed (a : Affix) (P : Affix → Text → Prop) (z : Text) :=
  ∃ b, Effective a b ∧ P b z

theorem licensed_iff (a : Affix) (P : Affix → Text → Prop) (z : Text) :
    Licensed a P z ↔ P (effective a) z := by
  simp only [Licensed,effective_iff,exists_eq_left]

/-! ## Two cuts at the penultimate

First generate all eligible results of a single edit. For optional
lengthening actually form a shortened trial and test it before passing
its new vowel to 93. Filtering the possible output shapes once keeps
overlapping grounds for the same loss from duplicating an analysis.
-/

structure Medial where
  root : Verb := .other
  left : Text
  v : Char
  last : Char
  next : AffixId := .other
  mit : Bool := false
  disaffection : Bool := false
  preverbs : List Text := []
  vedic : Bool := false

def ask (x : Medial) (a : Affix) (v : Char) (z : Text) : Penult :=
  {verb := x.root,left := x.left,middle := v,last := x.last,following := a,
   next := x.next,mit := x.mit,disaffection := x.disaffection,
   preverbs := x.preverbs,vedic := x.vedic,out := z}

def single (q : Penult) :=
  conceal q || spoil q || aversion q || cause q || khac q || delight q ||
  cover q || four q || five q || spread q || eat q

def Single (q : Penult) :=
  Conceal q ∨ Spoil q ∨ Aversion q ∨ Cause q ∨ Khac q ∨ Delight q ∨
  Cover q ∨ Four q ∨ Five q ∨ Spread q ∨ Eat q

theorem single_iff (q : Penult) : single q = true ↔ Single q := by
  simp only [single,Bool.or_eq_true,exactConceal.iff_spec,exactSpoil.iff_spec,
    exactAversion.iff_spec,exactCause.iff_spec,exactKhac.iff_spec,exactDelight.iff_spec,
    exactCover.iff_spec,exactFour.iff_spec,exactFive.iff_spec,exactSpread.iff_spec,
    exactEat.iff_spec,Single,or_assoc]

def second (x : Medial) (a : Affix) (z : Text) :=
  ['a','i','u','f'].any fun v =>
    cause (ask x a x.v (x.left ++ [v,x.last])) && restore (ask x a v z)

def Second (x : Medial) (a : Affix) (z : Text) :=
  ∃ v, Cause (ask x a x.v (x.left ++ [v,x.last])) ∧ Restore (ask x a v z)

theorem second_iff (x : Medial) (a : Affix) (z : Text) :
    second x a z = true ↔ Second x a z := by
  simp only [second,List.any_eq_true,Bool.and_eq_true,exactCause.iff_spec,
    exactRestore.iff_spec,Second]
  apply exists_congr
  intro v
  apply and_iff_right_of_imp
  rintro ⟨_,_,_,h⟩
  simp only [Lengths,ask] at h
  rcases h with h | h | h | h <;> simp [h.1]

def alternatives (x : Medial) :=
  (x.left ++ [x.last]) :: (['a','A','i','I','u','U','f','F','x','o'].map
    fun c => x.left ++ [c,x.last])

def medial (x : Medial) (a : Affix) :=
  let b := effective a
  (alternatives x).filter fun z => single (ask x b x.v z) || second x b z

def Changed (x : Medial) (a : Affix) (z : Text) :=
  Single (ask x a x.v z) ∨ Second x a z

theorem exhaust (x : Medial) (a : Affix) (z : Text) (h : Changed x a z) :
    z ∈ alternatives x := by
  apply Classical.byContradiction
  intro n
  simp only [alternatives,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
    or_false,not_or] at n
  obtain ⟨elision,sa,la,si,li,su,lu,sr,lr,sl,so⟩ := n
  have d : x.last = 'd' → z ≠ x.left ++ ['a','d'] := by
    intro e
    rw [← e]
    exact sa
  have j : x.last = 'h' → z ≠ x.left ++ ['U','h'] := by
    intro e
    rw [← e]
    exact lu
  simp only [Changed,Single,Second,Conceal,Spoil,Aversion,Cause,Khac,Shorten,
    Delight,Cover,Four,Reduce,Five,Spread,Eat,Lose,Restore,Lengths,ask,
    elision,sa,la,si,li,su,lu,sr,lr,sl,so,
    and_false,or_false,false_or,false_and,exists_false] at h
  rcases h with h | h | h | h
  · exact j h.2.2.1 h.2.2.2.2
  · exact d h.1.2.2.1 h.1.2.2.2
  · exact d h.1.2.2.1 h.1.2.2.2
  · exact d h.1.2.2.1 h.1.2.2.2

-- connects: Panini.Certified.Retention | Panini.Certified.StemElisions | medial_iff | Apit supplies the effective nasal marker for losses while a mit shortening can feed the length alternative at the next suffix.
theorem medial_iff (x : Medial) (a : Affix) (z : Text) :
    z ∈ medial x a ↔ Licensed a (Changed x) z := by
  rw [licensed_iff,medial]
  apply search_iff _ (exhaust x (effective a))
  intro t
  simp only [Bool.or_eq_true,single_iff,second_iff,Changed]

/-! ## Hlād before niṣṭhā

Trace the lexical shortening specifically, then pass its output and the
same ending to 8.2.42. Intervening sounds like iṭ block the second step.
The trace assumes no intervening rewrite of the shortened root.
-/

def nistha (e : Batch.B187.Ending) (between : Text) : Affix :=
  match e with
  | .kta => {tag := .kta,sounds := between ++ "ta".toList,marks := ['k']}
  | .ktavatu => {tag := .ktavatu,sounds := between ++ "tavat".toList,marks := ['k','u']}
  | .other => {sounds := between}

def afterShortening (e : Batch.B187.Ending) (between stem : Text) :
    FinalConsonants.Frame :=
  {key := "hlAd",lead := stem.dropLast,last := stem.getLastD '?',
   ending := e,intervening := between}

def nasal (x : Medial) (e : Batch.B187.Ending) (between : Text) :=
  let t := x.left ++ ['a',x.last]
  if delight (ask x (nistha e between) x.v t) then
    FinalConsonants.operations .contact (afterShortening e between t)
  else []

-- connects: Panini.Certified.StemElisions | Panini.Certified.FinalConsonants | nasal_iff | A shortened hlād exposes the final d to niṣṭhā nasalization only at direct contact.
theorem nasal_iff (x : Medial) (e : Batch.B187.Ending) (between z : Text) :
    z ∈ nasal x e between ↔
      x.root = .hlad ∧ x.v = 'A' ∧ x.last = 'd' ∧ between = [] ∧
      ((e = .kta ∧ z = x.left ++ "anna".toList) ∨
       (e = .ktavatu ∧ z = x.left ++ "annavat".toList)) := by
  have step (f : FinalConsonants.Frame) :
      z ∈ FinalConsonants.operations .contact f ↔
      FinalConsonants.prescription .contact ⟨f,z⟩ :=
    (FinalConsonants.test_iff _ ⟨f,z⟩).symm.trans (FinalConsonants.exactContact.iff_spec _)
  simp only [nasal,List.mem_ite_nil_right,exactDelight.iff_spec,step,Delight,Reduce,ask]
  by_cases h : x.last = 'd'
  · cases e <;> simp [h,nistha,FinalConsonants.prescription,FinalConsonants.authorized,
      FinalConsonants.contactForm,afterShortening,and_assoc]
  · simp [h]

/-! ## Short i, long ī or deletion

At jahāti the actual y onset overrides both lengths. Among the other
outcomes the lexical prescriptions take priority over the shared
śnā/abhyasta ones. The general ī replacement outranks simple loss.
-/

structure Final where
  root : LongRoot
  left : Text
  last : Char
  sna : Bool := false
  abhyasta : Bool := false
  ghu : Bool := false

def site (x : Final) (a : Affix) (z : Text) : Long :=
  ⟨x.root,x.left,x.last,x.sna,x.abhyasta,x.ghu,a,z⟩

def special (q : Long) :=
  runFinal (particular .daridra 'A') [['i']] q ||
  runFinal (particular .bhi 'I') [['i'],['I']] q ||
  runFinal (particular .jahati 'A') [['i'],['I']] q ||
  runFinal leaveHi [['i'],['I'],['A']] q

def Special (q : Long) := Poor q ∨ Fear q ∨ Leave q ∨ LeaveHi q

def finalStems (x : Final) (a : Affix) :=
  let q := site x (effective a)
  prefer ([x.left].filter fun t => runFinal leaveY [[]] (q t))
    (prefer ([x.left ++ ['i'],x.left ++ ['I'],x.left ++ ['A']].filter fun t => special (q t))
      (prefer ([x.left ++ ['I']].filter fun t => runFinal longI [['I']] (q t))
        ([x.left].filter fun t => runFinal longSite [[]] (q t))))

def FinalChoice (x : Final) (a : Affix) :=
  let q := site x a
  Preferred (fun t => LeaveY (q t))
    (Preferred (fun t => Special (q t))
      (Preferred (fun t => LongI (q t)) (fun t => DropLong (q t))))

-- connects: Panini.Certified.Retention | Panini.Certified.StemElisions | final_iff | The apit ending feeds the same consonant test for the lexical i alternatives and the displaced general long vowel.
theorem final_iff (x : Final) (a : Affix) (z : Text) :
    z ∈ finalStems x a ↔ Licensed a (FinalChoice x) z := by
  rw [licensed_iff,finalStems,FinalChoice]
  apply prefer_iff
  · apply search_iff (fun t => exactLeaveY.iff_spec _)
    intro t h
    exact List.mem_singleton.mpr h.2.2.2.2
  apply prefer_iff
  · apply search_iff
    · intro t
      simp only [special,Bool.or_eq_true,exactPoor.iff_spec,exactFear.iff_spec,
        exactLeave.iff_spec,exactLeaveHi.iff_spec,Special,or_assoc]
    · intro t h
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      apply Classical.byContradiction
      intro n
      simp only [not_or] at n
      simp only [Special,Poor,Fear,Leave,LeaveHi,TwoI,site,n.1,n.2.1,n.2.2,and_false,or_false] at h
  apply prefer_iff
  · apply search_iff (fun t => exactLongI.iff_spec _)
    intro t h
    exact List.mem_singleton.mpr h.2.2.2
  · apply search_iff (fun t => exactDropLong.iff_spec _)
    intro t h
    exact List.mem_singleton.mpr h.2

/-! ## The u of karoti

Take the complete visible karu constituent produced after guṇa. The
weak grade sees the historical suffix. Its result is then split afresh
for the m/v and y tests. The suffix itself is retained in this window.
-/

def make (prior base : Text) (a : Affix) (z : Text) : Make :=
  ⟨prior,base,.u,true,a,.visible a.sounds,z⟩

def grade (prior base : Text) (a : Affix) :=
  let t := prior ++ base.set 1 'u'
  if toU (make prior base a t) then some t else none

theorem grade_iff (prior base : Text) (a : Affix) (z : Text) :
    grade prior base a = some z ↔ ToU (make prior base a z) := by
  by_cases h : base = ['k','a','r','u']
  · simp [grade,exactToU.iff_spec,ToU,make,h]
    by_cases k : Weak a <;> simp [k,eq_comm]
  · simp [grade,exactToU.iff_spec,ToU,make,h]

def splitU (a : Affix) (t z : Text) : UChange :=
  {left := t.dropLast,last := t.getLastD '?',origin := .u,karoti := true,following := a,out := z}

def contractions (a : Affix) (t : Text) :=
  [t.dropLast].filter fun z => doMV (splitU a t z) || doY (splitU a t z)

def Contract (a : Affix) (t z : Text) := DoMV (splitU a t z) ∨ DoY (splitU a t z)

theorem contract_iff (a : Affix) (t z : Text) :
    z ∈ contractions a t ↔ Contract a t z := by
  apply search_iff
  · intro w
    simp only [Bool.or_eq_true,exactDoMV.iff_spec,exactDoY.iff_spec,Contract]
  · intro w h
    rcases h with h|h <;> exact List.mem_singleton.mpr h.2.2.2.2

def karoti (prior base : Text) (a : Affix) :=
  let b := effective a
  (grade prior base b).toList.flatMap fun t => prefer (contractions b t) [t]

def Karoti (prior base : Text) (a : Affix) (z : Text) :=
  ∃ t, ToU (make prior base a t) ∧ Preferred (Contract a t) (· = t) z

-- connects: Panini.Certified.Retention | Panini.Certified.StemElisions | karoti_iff | On a weak grade of karu the actual graded base is split again for mandatory loss before m, v or y.
theorem karoti_iff (prior base : Text) (a : Affix) (z : Text) :
    z ∈ karoti prior base a ↔ Licensed a (Karoti prior base) z := by
  simp only [karoti,List.mem_flatMap,Option.mem_toList,Option.mem_def,grade_iff,licensed_iff,Karoti]
  apply exists_congr
  intro t
  exact and_congr_right fun _ =>
    prefer_iff (contract_iff _ _) (fun _ => List.mem_singleton) z

/-! ## Weak nominal contacts

Recover bha from the actual ending. In particular jas and śas both
leave as, but only the latter can trigger the changes here.
-/

structure Member where
  prior : Text := []
  part : FinalPart
  body : Text
  mantra : Bool := false

def contact (x : Member) (e : VasuLoss.Ending) (z : Text) : Bha :=
  {prior := x.prior,part := x.part,body := x.body,mantra := x.mantra,
   bha := VasuLoss.status e == .bha,following := VasuLoss.following e,out := z}

def weakEdits (q : Bha) :=
  localEdit [.vasu,.kvasu] ['v','a','s'] ['u','s'] q ||
  localEdit [.vahNvi] ['v','A','h'] ['U','h'] q ||
  dropDhatu q || self q

theorem weakEdits_iff (q : Bha) :
    weakEdits q = true ↔ Vasu q ∨ Carrier q ∨ DropDhatu q ∨ Self q := by
  have v : localEdit [.vasu,.kvasu] ['v','a','s'] ['u','s'] q = true ↔ Vasu q :=
    exactVasu.iff_spec q
  have c : localEdit [.vahNvi] ['v','A','h'] ['U','h'] q = true ↔ Carrier q :=
    exactCarrier.iff_spec q
  simp only [weakEdits,Bool.or_eq_true,v,c,exactDropDhatu.iff_spec,exactSelf.iff_spec,or_assoc]

def edits (x : Member) :=
  List.insert (x.prior ++ x.body.tail)
    (List.insert (x.prior ++ x.body.dropLast) [x.prior ++ ['u','s'],x.prior ++ ['U','h']])

def oblique (x : Member) (e : VasuLoss.Ending) :=
  (edits x).filter fun z => weakEdits (contact x e z)

def Oblique (x : Member) (e : VasuLoss.Ending) (z : Text) :=
  (e = .sas ∨ e = .ta) ∧
  (((x.part = .vasu ∨ x.part = .kvasu) ∧ x.body = ['v','a','s'] ∧ z = x.prior ++ ['u','s']) ∨
   (x.part = .vahNvi ∧ x.body = ['v','A','h'] ∧ z = x.prior ++ ['U','h']) ∨
   (x.part = .dhatu ∧ ∃ p, x.body = p ++ ['A'] ∧ z = x.prior ++ p) ∨
   (x.mantra ∧ e = .ta ∧ x.part = .atman ∧ ∃ c t, x.body = c :: t ∧ z = x.prior ++ t))

-- connects: Panini.Whole.VasuLoss | Panini.Certified.StemElisions | oblique_iff | A live weak suP boundary licenses the altered final member and only the instrumental cell can license the mantra loss.
theorem oblique_iff (x : Member) (e : VasuLoss.Ending) (z : Text) :
    z ∈ oblique x e ↔ Oblique x e z := by
  apply search_iff
  · intro t
    rw [weakEdits_iff]
    have status : (VasuLoss.status e == .bha) = true ↔ e = .sas ∨ e = .ta := by
      rw [VasuLoss.designation]
      cases e <;> decide
    have inst : (VasuLoss.following e).tag = .inst ↔ e = .ta := by cases e <;> decide
    simp only [Vasu,Carrier,LocalEdit,DropDhatu,Self,contact,status,inst,Oblique]
    by_cases h : e = .sas ∨ e = .ta <;> simp only [h,true_and,false_and,and_false,or_false]
  · intro t h
    simp only [edits,List.mem_insert_iff,List.mem_cons,List.not_mem_nil,or_false]
    rcases h.2 with j|j|⟨_,p,k,rfl⟩|⟨_,_,_,c,u,k,rfl⟩
    · exact .inr (.inr (.inl j.2.2))
    · exact .inr (.inr (.inr j.2.2))
    · simp [k]
    · simp [k]

/-! ## The aṇ exception to preservation

Read the current last two segments, so a historical an alone does not
trigger either branch. The lexical flag at han or dhṛtarājan still
refers to the original entry.
-/

structure Pair where
  left : Text
  first : Char
  last : Char
  entry : AnPart := .other

def aN : Bases.Suffix :=
  {family := .afterSupThroughKap "aṇ",onset := .a,markers := [.«ṇ»]}

def designated :=
  Bases.classify Bases.bha ⟨[],some aN,.bha⟩

theorem designated_ok : designated = true := by
  rw [designated,Bases.exactBha.iff_spec]
  exact ⟨aN,rfl,⟨.inr ⟨_,rfl⟩,rfl⟩,by decide,.inr (by decide),rfl⟩

def loss (x : Pair) (z : Text) : An :=
  {left := x.left,penult := x.first,last := x.last,part := x.entry,bha := designated,
   following := {tag := .ani,sounds := ['a'],marks := ['R']},out := z}

def intact (x : Pair) (z : Text) : StemEndings.Nominal :=
  {bha := designated,prior := x.left,last := [x.first,x.last],
   following := {tag := .an,exposed := ['a']},sense := .other,out := z}

def keep (q : StemEndings.Nominal) :=
  q.anKeep && StemEndings.finalPair 'a' q.stem

def before (x : Pair) :=
  prefer ([x.left ++ ['n']].filter fun t => beforeAn (loss x t))
    ([x.left ++ [x.first,x.last]].filter fun t => keep (intact x t))

def Exceptional (x : Pair) :=
  (∃ p, x.left = p ++ ['z']) ∨ x.entry = .han ∨ x.entry = .dhrtarajan

def Before (x : Pair) (z : Text) :=
  x.first = 'a' ∧ x.last = 'n' ∧
    ((Exceptional x ∧ z = x.left ++ ['n']) ∨
     (¬Exceptional x ∧ z = x.left ++ ['a','n']))

theorem keep_iff (x : Pair) (z : Text) :
    keep (intact x z) = true ↔ x.first = 'a' ∧ x.last = 'n' ∧
      z = x.left ++ ['a','n'] := by
  have k : keep (intact x z) = true ↔
      StemEndings.AnKeep (intact x z) ∧ ∃ p, (intact x z).stem = p ++ ['a','n'] :=
    StemEndings.exactAn.iff_spec _
  rw [k]
  simp only [StemEndings.AnKeep,StemEndings.Uncut,intact,StemEndings.Nominal.stem,
    designated_ok,true_and,and_true]
  constructor
  · rintro ⟨h,p,d⟩
    have r := congrArg List.reverse d
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append,List.cons.injEq] at r
    exact ⟨r.2.1,r.1,by rw [h,r.1,r.2.1]⟩
  · rintro ⟨a,n,h⟩
    exact ⟨by rw [a,n,h],x.left,by rw [a,n]⟩

-- connects: Panini.Certified.StemElisions | Panini.Certified.StemEndings | before_iff | The aṇ loss defeats ordinary preservation only on the specified final segments or historical roots.
theorem before_iff (x : Pair) (z : Text) : z ∈ before x ↔ Before x z := by
  have l (t : Text) : t ∈ [x.left ++ ['n']].filter (fun w => beforeAn (loss x w)) ↔
      Exceptional x ∧ x.first = 'a' ∧ x.last = 'n' ∧ t = x.left ++ ['n'] := by
    simp only [List.mem_filter,List.mem_singleton,exactBeforeAn.iff_spec,BeforeAn,DropA,
      AnTest,loss,designated_ok,true_and,Exceptional,and_assoc]
    exact and_iff_right_of_imp (fun h => h.2.2.2)
  have k (t : Text) : t ∈ [x.left ++ [x.first,x.last]].filter (fun w => keep (intact x w)) ↔
      x.first = 'a' ∧ x.last = 'n' ∧ t = x.left ++ ['a','n'] := by
    rw [List.mem_filter,keep_iff,List.mem_singleton]
    exact and_iff_right_of_imp (fun h => by rw [h.1,h.2.1,h.2.2])
  rw [before,prefer_iff l k,Preferred,Before]
  by_cases h : Exceptional x <;> by_cases a : x.first = 'a' <;> by_cases n : x.last = 'n' <;>
    simp [h,a,n]

/-! ## Examples and competing licenses

Use the local test analyses of StemElisions, with apit status removed
from the initial marks wherever the search computes it.
-/

private def wisdom : Edge :=
  {left := "suD".toList,last := 'I',source := .sudhi,link := .gati,
   following := {sounds := "as".toList,series := .nominal}}

private def pressU : Edge :=
  {left := "sun".toList,last := 'u',source := .snu,
   following := {sounds := "anti".toList,series := .sarva}}

example : glides wisdom = ["suDiy".toList] := by decide
example : glides {wisdom with vedic := true} = ["suDy".toList,"suDiy".toList] := by decide
example : glides {wisdom with vedic := true,link := .otherMember} = [] := by decide
example : glides pressU = ["sunv".toList] := by decide
example : glides {pressU with left := "Apn".toList} = ["Apnuv".toList] := by decide

private def causativeAffix : Affix := {tag := .ni,sounds := ['i'],marks := ['R','c']}
private def calm : Medial := {left := ['S'],v := 'A',last := 'm',mit := true,next := .cin}

example : medial calm causativeAffix = ["Sam".toList,"SAm".toList] := by decide
example : medial {calm with next := .other} causativeAffix = ["Sam".toList] := by decide
example : medial {calm with mit := false} causativeAffix = [] := by decide
-- A formal grade probe. Lengthening the shortened input need not recover the old vowel.
example : medial {calm with v := 'o',next := .namul} causativeAffix =
    ["Sum".toList,"SUm".toList] := by decide
example : medial {root := .guh,left := ['g'],v := 'o',last := 'h'} causativeAffix =
    ["gUh".toList] := by decide
example : medial {root := .guh,left := ['g'],v := 'u',last := 'h'} causativeAffix = [] := by decide
example : medial {root := .dus,left := ['d'],v := 'o',last := 'z',disaffection := true}
    causativeAffix = ["dUz".toList,"doz".toList] := by decide

private def gladRoot : Medial := {root := .hlad,left := "hl".toList,v := 'A',last := 'd'}
example : medial gladRoot (nistha .kta []) = ["hlad".toList] := by decide
example : nasal gladRoot .kta [] = ["hlanna".toList] := by decide
example : nasal gladRoot .ktavatu [] = ["hlannavat".toList] := by decide
example : nasal gladRoot .kta ['i'] = [] := by decide

private def coverRoot : Medial :=
  {root := .chad,left := ['C'],v := 'A',last := 'd',preverbs := ["pra".toList]}
private def many : Medial :=
  {coverRoot with preverbs := ["sam".toList,"upa".toList,"ati".toList]}

example : medial coverRoot {tag := .gha,sounds := ['a']} = ["Cad".toList] := by decide
example : medial many {tag := .gha,sounds := ['a']} = [] := by decide
example : medial many {tag := .is,sounds := "is".toList} = ["Cad".toList] := by decide

private def flight : Medial := {root := .pat,left := "pap".toList,v := 'a',last := 't'}
private def ima : Affix := {sounds := "ima".toList,marks := ['k'],tense := .lit}
private def food : Medial :=
  {root := .ghasFromAd,left := ['G'],v := 'a',last := 's',vedic := true}
private def ang : Affix := {tag := .ang,sounds := ['a'],marks := ['N']}

example : medial flight ima = [] := by decide
example : medial {flight with vedic := true} ima = ["papt".toList] := by decide
example : medial food ang = ["Gs".toList] := by decide
example : medial {food with vedic := false} ang = [] := by decide
-- 98 and 100 can both apply, still giving one output.
example : medial food {ang with tag := .other} = ["Gs".toList] := by decide
example : medial {root := .bhas,left := "baB".toList,v := 'a',last := 's',vedic := true}
    {series := .sarva,sounds := "tAm".toList} = ["baBs".toList] := by decide

private def dualTas : Affix := {sounds := "tas".toList,series := .sarva}
private def yAt : Affix := {dualTas with sounds := "yAt".toList}
private def fearRoot : Final :=
  {root := .bhi,left := "biB".toList,last := 'I',abhyasta := true}
private def leaveRoot : Final :=
  {root := .jahati,left := "jah".toList,last := 'A',abhyasta := true}

example : finalStems fearRoot dualTas = ["biBi".toList,"biBI".toList] := by decide
example : finalStems fearRoot {dualTas with marks := ['p']} = [] := by decide
example : finalStems {root := .daridra,left := "daridr".toList,last := 'A',abhyasta := true}
    dualTas = ["daridri".toList] := by decide
example : finalStems leaveRoot {dualTas with tag := .hi,sounds := "hi".toList} =
    ["jahi".toList,"jahI".toList,"jahA".toList] := by decide
example : finalStems leaveRoot yAt = ["jah".toList] := by decide

example : karoti [] "karu".toList yAt = ["kur".toList] := by decide
example : karoti [] "karu".toList dualTas = ["kuru".toList] := by decide
example : karoti [] "karu".toList {dualTas with sounds := "vas".toList} = ["kur".toList] := by decide
example : karoti [] "karu".toList {yAt with marks := ['p']} = [] := by decide
example : karoti [] "kuru".toList yAt = [] := by decide

private def known : Member := {prior := "vid".toList,part := .vasu,body := "vas".toList}
private def soul : Member := {part := .atman,body := "Atman".toList,mantra := true}

example : oblique known .sas = ["vidus".toList] := by decide
example : oblique known .jas = [] := by decide
example : oblique {prior := "prazWa".toList,part := .vahNvi,body := "vAh".toList} .ta =
    ["prazWaUh".toList] := by decide
example : oblique {prior := "kIlAla".toList,part := .dhatu,body := "pA".toList} .ta =
    ["kIlAlap".toList] := by decide
example : oblique soul .ta = ["tman".toList] := by decide
example : oblique soul .sas = [] := by decide
example : oblique {soul with mantra := false} .ta = [] := by decide

private def craftsman : Pair := {left := "takz".toList,first := 'a',last := 'n'}

example : before craftsman = ["takzn".toList] := by decide
example : before {craftsman with left := "sAm".toList} = ["sAman".toList] := by decide
example : before {craftsman with left := ['h'],entry := .han} = ["hn".toList] := by decide
example : before {craftsman with last := 'k'} = [] := by decide

end Panini.Whole.StemElisionChoice
