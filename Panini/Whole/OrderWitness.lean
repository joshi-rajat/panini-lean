import Panini.Derivation.MemberPrecedence
import Panini.Whole.RuGrammar

/-!
# A bahuvrīhi heard before short a

Read the ordinary masculine singular citations produced by MemberPrecedence.
Recover the ordered stem and run its *unpaused* su contact anew. The recorded
citation is evidence for a stem, never a visarga undergoing a change to r.
The right word is supplied as short a and an arbitrary remaining phone list.
Keep that list unchanged, writing continuous IAST without avagraha.

The domain of the earlier description analysis is inherited. Take the
qualifier or niṣṭhā analysis, external relation, short simple themes, loss
of inner endings and absence of further stem edits as given. There is just
one optional pair here. No generalization to the rest of the open class,
Vedic protections, pluta, accent, or optional later consonant changes.
Ru.grammar treats final -as. The new step determines from the actual
compound whether that policy applies or -is and -us retain r.

Kāśikā on 2.2.37, first two examples after the optional niṣṭhā placement,
gives agnyāhitaḥ and āhitāgniḥ. Bālamanoramā there has the expansion
with yena. Agreement with MemberPrecedence.fire is for this singular
pair up to order of enumeration.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.37.htm

Kāśikā on 8.2.66 gives agniratra, vāyuratra. Compare the exclusions
after the question about the left context at 8.3.17 and the restriction
to khar or pause at 8.3.15.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.66.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.17.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.15.htm

Kāśikā at 6.1.113 has vṛkṣo 'tra, priority over y and visibility of ru,
then agniratra under ataḥ iti kim. For guṇa and pūrvarūpa see 6.1.87
(tavodakam) and 6.1.109 (vāyo 'tra), using the Kāśikā headings.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.113.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.87.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.109.htm

Predictions with atra are āhitāgniratra and agnyāhito 'tra. The latter
is stored as agnyāhitotra. These joined compounds are not quotations.
-/

namespace Panini.Whole.OrderWitness

open Batch Certified
open Derivation.MemberPrecedence

structure Input where
  d : Description
  left : String
  right : String
  qualifier : Bool
  suffix : B023.Krt

def Feature (i : Input) : Prop :=
  i.qualifier = true ∨ i.suffix = .kta ∨ i.suffix = .ktavatu

def Exchange (i : Input) : Prop :=
  i.suffix = .kta ∧ i.left = "āhita" ∧ i.right = "agni"

instance (i : Input) : Decidable (Feature i) := by unfold Feature; infer_instance
instance (i : Input) : Decidable (Exchange i) := by unfold Exchange; infer_instance

def Domain (i : Input) : Prop :=
  external i.d ∧ Feature i ∧ ∃ l r, split? i.left = some l ∧ split? i.right = some r

/-- A valid singular has a two-character citation tail in this fragment. -/
def recover (w : String) : Option Stem :=
  match readTail w with
  | some (.sg,v) => some ⟨String.mk (w.data.reverse.drop 2).reverse,v⟩
  | _ => none

def citation (s : Stem) := s.base ++ tail .sg s.theme

theorem recovers (s : Stem) : recover (citation s) = some s := by
  rcases s with ⟨b,v⟩
  simp only [citation,recover,read_append,String.data_append,List.reverse_append]
  cases v <;> change some (Stem.mk (String.mk b.data.reverse.reverse) _) = _ <;>
    simp

def packed (l r : Stem) : Stem := ⟨stitch l r.base,r.theme⟩

def checkpoint (l r : Stem) := (citation (packed l r), some (packed l r))

def prepare (i : Input) : List (String × Option Stem) :=
  (describe i.d .sg i.left i.right i.qualifier i.suffix).map fun w => (w,recover w)

def Authorized (i : Input) (w : String) (s : Option Stem) :=
  external i.d ∧ Feature i ∧ ∃ l r, split? i.left = some l ∧ split? i.right = some r ∧
    ((w,s) = checkpoint l r ∨ (Exchange i ∧ (w,s) = checkpoint r l))

private theorem single (x y : String) (l r : Stem)
    (hx : split? x = some l) (hy : split? y = some r) :
    (spell .sg (x,y)).map (fun w => (w,recover w)) = [checkpoint l r] := by
  rw [spell_pair .sg x y l r hx hy]
  change [(citation (packed l r), recover (citation (packed l r)))] = _
  rw [recovers]
  rfl

theorem prepared (i : Input) (l r : Stem)
    (hl : split? i.left = some l) (hr : split? i.right = some r) :
    prepare i = if external i.d ∧ Feature i then
      checkpoint l r :: (if Exchange i then [checkpoint r l] else []) else [] := by
  rw [prepare,describe_eq]
  by_cases h : external i.d
  · rw [if_pos h]
    by_cases e : Exchange i
    · have f : Feature i := .inr (.inl e.1)
      unfold Feature at f
      unfold Exchange at e
      unfold Feature Exchange
      rw [if_pos e,if_pos (And.intro h f),if_pos e,List.map_append,
        single _ _ _ _ hl hr,single _ _ _ _ hr hl]
      rfl
    · unfold Exchange at e
      by_cases f : Feature i <;> unfold Feature at f <;>
        simp [Exchange,Feature,e,h,f,single _ _ _ _ hl hr]
  · rw [if_neg h,if_neg (fun hf => h hf.1)]
    rfl

private theorem missing (i : Input) (h : split? i.left = none ∨ split? i.right = none) :
    prepare i = [] := by
  rw [prepare,describe_eq]
  rcases h with h | h
  · cases e : split? i.right <;> simp [spell,join?,h,e]
  · cases e : split? i.left <;> simp [spell,join?,h,e]

theorem prepare_iff (i : Input) (w : String) (s : Option Stem) :
    (w,s) ∈ prepare i ↔ Authorized i w s := by
  cases hl : split? i.left with
  | none => simp [missing i (.inl hl),Authorized,hl]
  | some l =>
    cases hr : split? i.right with
    | none => simp [missing i (.inr hr),Authorized,hr]
    | some r =>
      rw [prepared i l r hl hr]
      by_cases h : external i.d <;> by_cases f : Feature i <;> by_cases e : Exchange i <;>
        simp [Authorized,hl,hr,h,f,e]

def front : Pass Input String (Option Stem) where
  accepts := Domain
  allows := Authorized
  run := prepare
  checked := prepare_iff
  progress := by
    intro i
    constructor
    · rintro ⟨h,f,l,r,hl,hr⟩
      exact ⟨_,_,h,f,l,r,hl,hr,.inl rfl⟩
    · rintro ⟨_,_,h,f,l,r,hl,hr,_⟩
      exact ⟨h,f,l,r,hl,hr⟩

/-! ## A fresh exterior contact at the restored singular -/

abbrev Rest := List B126.Phone

inductive Decision where
  | retainR | absorbA
  deriving DecidableEq, Repr

def shortSite (b : String) (rs : Rest) : Ru.Site :=
  {body := b, right := .p .a :: rs}

-- connects: Panini.Whole.RuGrammar | Panini.Whole.RuFinish | absorbed | The ordinary -as continuation has a single treatment even though the general grammar also handles protected vowel contacts and y.
theorem absorbed (b : String) (rs : Rest) :
    (Ru.grammar Ru.chosen).outputs (shortSite b rs) = [b ++ ("o" ++ Ru.spell rs)] := by
  have h : Ru.elision (shortSite b rs) = .absorb := by
    apply (Ru.elision_iff _).1.mpr
    intro g
    cases g <;> simp [Ru.Reason,Ru.SameQuarter,Ru.Site.recital,shortSite]
  rw [Ru.actual,Ru.schedule]
  change [Ru.elision (shortSite b rs)].map (Ru.write (shortSite b rs)) = _
  rw [h]
  rfl

open Hiatus in
def uTest (vowel : Sound) : RSite :=
  ⟨lit vowel,{x := lit .r,y := lit .a,out := .replace [lit .u,lit .a]},.ru⟩

open Sibilants in
def yTest (vowel : Sound) : Glide :=
  {c := {propose (lit .r) (lit .a) (lit .y) with before := [lit vowel]},sourceRu := true}

/-- Require the tagged r and exclude all three changes at this short-a onset. -/
def keepR (body : List Char) (vowel : Sound) : Bool :=
  Pause.ruRun ⟨body,'s',true,(body,.ru)⟩ &&
    !Pause.visargaRun ⟨body,.ru,.across (.vowel .a),body ++ ['ḥ']⟩ &&
    !Hiatus.substitute Hiatus.atShort (uTest vowel) && !Sibilants.glideY (yTest vowel)

-- connects: Panini.Certified.Hiatus | Panini.Certified.Sibilants | retention | The same preceding vowel must escape both u and y before the tagged r can be retained.
theorem retention (body : List Char) (vowel : Sound) (h : vowel = .i ∨ vowel = .u) :
    keepR body vowel = true := by
  have noU : ¬ Hiatus.RuA (uTest vowel) := by
    rintro ⟨⟨_,⟨a,_⟩,_⟩,_⟩
    rcases h with rfl | rfl <;> cases a
  have noY : ¬ Sibilants.GlideYSpec (yTest vowel) := by
    rintro ⟨_,_,_,l,_⟩
    rcases h with rfl | rfl <;>
      simp [Sibilants.Left,Sibilants.ABefore,Sibilants.Named,yTest,Sibilants.propose,
        Sibilants.base,Sibilants.lit,B126.Phone.radical] at l
  have nu : Hiatus.substitute Hiatus.atShort (uTest vowel) = false :=
    Bool.eq_false_iff.mpr (fun h => noU ((Hiatus.exactRuA.iff_spec _).mp h))
  have ny : Sibilants.glideY (yTest vowel) = false :=
    Bool.eq_false_iff.mpr (fun h => noY ((Sibilants.exactGlideY.iff_spec _).mp h))
  rw [keepR,nu,ny,(Pause.ordinary body).1]
  rfl

def continueAt (b : String) (rs : Rest) : List Char → List (Decision × String)
  | ['a','s'] =>
    ((Ru.grammar Ru.chosen).outputs (shortSite b rs)).map (Decision.absorbA,·)
  | ['i','s'] =>
    if keepR (b.data ++ ['i']) .i then [(.retainR,b ++ ("ira" ++ Ru.spell rs))] else []
  | ['u','s'] =>
    if keepR (b.data ++ ['u']) .u then [(.retainR,b ++ ("ura" ++ Ru.spell rs))] else []
  | _ => []

def contact (rs : Rest) (s : Stem) : List (Decision × String) :=
  (B128.nominal s.theme.series .short .su .masc .ordinary).flatMap (continueAt s.base rs)

def reflex (rs : Rest) (s : Stem) : Decision × String :=
  match s.theme with
  | .a => (.absorbA,s.base ++ ("o" ++ Ru.spell rs))
  | .i => (.retainR,s.base ++ ("ira" ++ Ru.spell rs))
  | .u => (.retainR,s.base ++ ("ura" ++ Ru.spell rs))

-- connects: Panini.Batch.B128 | Panini.Whole.RuGrammar | contact_eq | Precisely the short-a theme places the recovered nominative in the final-as grammar.
theorem contact_eq (rs : Rest) (s : Stem) : contact rs s = [reflex rs s] := by
  rcases s with ⟨b,v⟩
  cases v with
  | a =>
    change ((Ru.grammar Ru.chosen).outputs (shortSite b rs)).map (Decision.absorbA,·) ++ [] = _
    rw [absorbed]
    rfl
  | i =>
    change continueAt b rs ['i','s'] ++ [] = _
    rw [continueAt,if_pos (retention _ _ (.inl rfl))]
    rfl
  | u =>
    change continueAt b rs ['u','s'] ++ [] = _
    rw [continueAt,if_pos (retention _ _ (.inr rfl))]
    rfl

def soundPass (rs : Rest) : Pass (Option Stem) Decision String where
  accepts o := ∃ s, o = some s
  allows o t w := ∃ s, o = some s ∧ (t,w) = reflex rs s
  run o := o.toList.flatMap (contact rs)
  checked o t w := by cases o <;> simp [contact_eq]
  progress o := by
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨_,_,s,rfl,rfl⟩
    · rintro ⟨_,_,s,h,_⟩
      exact ⟨s,h⟩

theorem feeds (rs : Rest) : front.Feeds (soundPass rs) := by
  rintro _ _ _ ⟨_,_,_,_,_,_,h | ⟨_,h⟩⟩ <;> exact ⟨_,congrArg Prod.snd h⟩

def pipeline (rs : Rest) := front.chain (soundPass rs) (feeds rs)

def Reading (i : Input) (rs : Rest) (w : String) : Prop :=
  external i.d ∧ Feature i ∧ ∃ l r, split? i.left = some l ∧ split? i.right = some r ∧
    (w = (reflex rs (packed l r)).2 ∨ (Exchange i ∧ w = (reflex rs (packed r l)).2))

-- connects: Panini.Derivation.MemberPrecedence | Panini.Whole.RuGrammar | sound_complete | The only extra route to the connected phrase comes from reversing the optional participial pair, which also changes the exterior decision.
theorem sound_complete (i : Input) (rs : Rest) (w : String) :
    w ∈ (pipeline rs).outputs i ↔ Reading i rs w := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨p,o,t⟩,⟨h,f,l,r,hl,hr,m⟩,s,ho,hw⟩
    refine ⟨h,f,l,r,hl,hr,?_⟩
    change o = some s at ho
    change (t,w) = reflex rs s at hw
    subst o
    rcases m with k | ⟨e,k⟩
    · have eq : s = packed l r := Option.some.inj (congrArg Prod.snd k)
      subst s
      exact .inl (congrArg Prod.snd hw)
    · have eq : s = packed r l := Option.some.inj (congrArg Prod.snd k)
      subst s
      exact .inr ⟨e,congrArg Prod.snd hw⟩
  · rintro ⟨h,f,l,r,hl,hr,hw | ⟨e,hw⟩⟩
    · subst w
      exact ⟨(_,_,_),⟨h,f,l,r,hl,hr,.inl rfl⟩,packed l r,rfl,rfl⟩
    · subst w
      exact ⟨(_,_,_),⟨h,f,l,r,hl,hr,.inr ⟨e,rfl⟩⟩,packed r l,rfl,rfl⟩

theorem continues (rs : Rest) {i p s} (h : (p,s) ∈ prepare i) :
    ∃ t w, ((p,s,t),w) ∈ (pipeline rs).run i :=
  front.continues (soundPass rs) (feeds rs) h

theorem progress (i : Input) (rs : Rest) :
    Domain i ↔ (pipeline rs).run i ≠ [] := (pipeline rs).productive i

/-- Each of the at most two orientations invokes a single exterior contact.
All traversals are over finite lists, without a fuel parameter. -/
theorem bound (i : Input) (rs : Rest) : ((pipeline rs).run i).length ≤ 2 := by
  by_cases d : Domain i
  · obtain ⟨h,f,l,r,hl,hr⟩ := d
    by_cases e : Exchange i <;>
      simp [pipeline,Pass.chain,front,prepared i l r hl hr,h,f,e,checkpoint,soundPass,contact_eq]
  · have e := Classical.byContradiction (fun h => d ((progress i rs).mpr h))
    rw [e]
    decide

def fireInput (d : Description) (q : Bool) : Input := ⟨d,"āhita","agni",q,.kta⟩

theorem fire_forms (d : Description) (q : Bool) (rs : Rest) :
    (pipeline rs).outputs (fireInput d q) = if external d then
      ["āhitāgn" ++ ("ira" ++ Ru.spell rs),"agnyāhit" ++ ("o" ++ Ru.spell rs)] else [] := by
  rw [pipeline,Pass.outputs_chain]
  simp only [Pass.outputs,front,prepare,fireInput,fire]
  split
  · have hi : recover "āhitāgniḥ" = some ⟨"āhitāgn",.i⟩ := recovers ⟨"āhitāgn",.i⟩
    have ha : recover "agnyāhitaḥ" = some ⟨"agnyāhit",.a⟩ := recovers ⟨"agnyāhit",.a⟩
    simp only [Pass.outputs,soundPass,List.map_cons,List.map_nil,hi,ha,List.flatMap_cons,
      List.flatMap_nil,Option.toList_some,contact_eq,List.append_nil,List.cons_append,
      List.nil_append]
    rfl
  · rfl

/-- A common right continuation can never hide the difference between
the two orders. This is after external sandhi, beyond the pausal test. -/
theorem distinguishes (l r : String) (rs : Rest) :
    l ++ ("ira" ++ Ru.spell rs) ≠ r ++ ("o" ++ Ru.spell rs) := by
  intro h
  have k := congrArg String.data h
  simp only [String.data_append,← List.append_assoc,List.append_cancel_right_eq] at k
  have last := congrArg (fun cs : List Char => cs.reverse.head?) k
  simp only [List.reverse_append] at last
  change some 'a' = some 'o' at last
  cases last

/-- Even with the left body unknown, the absorbed onset identifies the
agni-first orientation in this contrast. -/
theorem agni_first (d : Description) (q : Bool) (rs : Rest) (b : String) :
    b ++ ("o" ++ Ru.spell rs) ∈ (pipeline rs).outputs (fireInput d q) ↔
      external d ∧ b = "agnyāhit" := by
  rw [fire_forms]
  by_cases h : external d
  · rw [if_pos h]
    have excl := Ne.symm (distinguishes "āhitāgn" b rs)
    simp only [List.mem_cons,List.not_mem_nil,or_false,excl,false_or,h,true_and]
    constructor
    · intro e
      have k := congrArg String.data e
      simp only [String.data_append,List.append_cancel_right_eq] at k
      exact congrArg String.mk k
    · rintro rfl
      rfl
  · simp [h]

def atra : Rest := [.p .t,.p .r,.p .a]
def bearer : Description := ⟨0,1,2,.ins⟩

theorem examples :
    (pipeline atra).outputs (fireInput bearer false) = ["āhitāgniratra","agnyāhitotra"] := by
  rw [fire_forms,if_pos (by decide)]
  rfl

theorem controls :
    "agnyāhitaratra" ∉ (pipeline atra).outputs (fireInput bearer false) ∧
    (pipeline atra).outputs (fireInput {bearer with external := 1} false) = [] ∧
    (pipeline atra).outputs (fireInput {bearer with relation := .nom} false) = [] := by
  rw [examples,fire_forms,if_neg (by decide),fire_forms,if_neg (by decide)]
  decide

end Panini.Whole.OrderWitness
