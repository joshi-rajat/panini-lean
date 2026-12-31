import Panini.Whole.Attachment
import Panini.Certified.NasalPositions
import Panini.Certified.StemLength
import Panini.Certified.AccentBases
import Panini.Certified.ClusterChanges

/-!
# The nasal of trayāṇām and caturṇām

Ordinary, simple, masculine cardinal tri and catur, in connected speech.
The input gives the citation, the actual stem, a cardinal count and a live
case row (none for no live suP). A dependent numeral is outside this
principal-numeral domain. This matters specifically for catur in 7.1.55.
We report the inflected word and the independent udātta tier. No dependent
svarita, external sandhi, compound derivation, feminine tisṛ/catasṛ,
Vedic variants, ṣaṭ generalization or verbal num is claimed.

Use the 7.1.53 substitution before testing the short vowel. The ṭ-marked
augment belongs on the *ending*. Only after it is there may the stem
lengthen before nām. The onset n is hal but not jhal, so the numeral
ending accent survives the penult test. In catur the same augment directly
follows r. In trayā the a, y and ā intervene and all three must pass.
Kāśikā, especially the specific examples under 7.1.53, 55 and 6.1.179
(numbering of the project's table).
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.179.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
-/

namespace Panini.Whole.CountNum
open Batch Certified
open B163 (Phone Stem)
open Sound B163.Phone
local instance : Coe Sound Phone := ⟨Phone.listed⟩

def tri : Stem := [t,r,i]
def four : Stem := [c,a,t,u,r]
def traya : Stem := [t,r,a,y,a]
def longTraya : Stem := [t,r,a,y,aa]
def bare : Stem := [aa,m]
def nam : Stem := listed n :: bare

structure Input where
  lemma : String
  stem : Stem
  count : Nat
  cas : Option B161.Case
  subordinate : Bool := false

def Three (x : Input) := x.lemma = "tri" ∧ x.stem = tri ∧ x.count = 3
def Four (x : Input) := x.lemma = "catur" ∧ x.stem = four ∧ x.count = 4
def Domain (x : Input) :=
  x.cas = some .gen ∧ x.subordinate = false ∧ (Three x ∨ Four x)

def col : B063.Count → B161.Count
  | .sg => .sg | .du => .du | .pl => .pl

def slot (x : Input) : Option (B161.Case × B161.Count) :=
  x.cas.bind fun k => (Integration.NumberCase.number? x.count).map fun v => (k,col v)

theorem slot_iff (x : Input) :
    slot x = some (.gen,.pl) ↔ x.cas = some .gen ∧ 3 ≤ x.count := by
  rw [← show Nominal.Numbered x.count .pl ↔ 3 ≤ x.count from Iff.rfl,
    ← Nominal.column]
  unfold slot
  cases x.cas <;> cases Integration.NumberCase.number? x.count with
  | none => simp
  | some k => cases k <;> simp [col]

def following (x : Input) : NasalPositions.Am :=
  if slot x = some (.gen,.pl) then .genitivePlural
  else if slot x = some (.loc,.sg) then .locativeSingular else .other

def analysis (x : Input) : NasalPositions.Three :=
  ⟨x.stem,x.lemma == "tri",following x⟩

def proposals (x : Input) : List Stem :=
  if x.lemma = "tri" then
    if x.count == 3 && !x.subordinate then NasalPositions.traya (analysis x) else []
  else if x.lemma == "catur" && x.stem == four && x.count == 4 then [x.stem] else []

private theorem proposals_iff (x : Input) (b : Stem) :
    b ∈ proposals x ↔
      (Three x ∧ x.subordinate = false ∧ x.cas = some .gen ∧ b = traya) ∨
      (Four x ∧ b = four) := by
  have h : b ∈ NasalPositions.traya (analysis x) ↔
      NasalPositions.Traya ⟨analysis x,b⟩ :=
    (CompoundGender.check_iff NasalPositions.traya ⟨analysis x,b⟩).symm.trans
      (NasalPositions.exactTraya.iff_spec _)
  have ha : following x = .genitivePlural ↔ x.cas = some .gen ∧ 3 ≤ x.count := by
    rw [← slot_iff]
    unfold following
    split
    · exact iff_of_true rfl (by assumption)
    · split <;> exact iff_of_false (by decide) (by assumption)
  by_cases e : x.lemma = "tri"
  · have ne : x.lemma ≠ "catur" := by rw [e]; decide
    rw [proposals,if_pos e,List.mem_ite_nil_right,h]
    constructor
    · rintro ⟨ok,_,hc,hs,ho⟩
      simp at ok
      exact .inl ⟨⟨e,hs,ok.1⟩,ok.2,(ha.mp hc).1,ho⟩
    · rintro (⟨ht,hs,hc,ho⟩ | ⟨hf,_⟩)
      · exact ⟨by simp [ht.2.2,hs],by simp [analysis,e],
          ha.mpr ⟨hc,by rw [ht.2.2]; decide⟩,ht.2.1,ho⟩
      · exact (ne hf.1).elim
  · rw [proposals,if_neg e,List.mem_ite_nil_right,List.mem_singleton]
    simp only [Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨⟨⟨hk,hb⟩,hn⟩,rfl⟩
      exact .inr ⟨⟨hk,hb,hn⟩,hb⟩
    · rintro (⟨ht,_⟩ | ⟨hf,ho⟩)
      · exact (e ht.1).elim
      · exact ⟨⟨⟨hf.1,hf.2.1⟩,hf.2.2⟩,ho.trans hf.2.1.symm⟩

def request (x : Input) (b : Stem) : Augments.Nominal :=
  {slot := slot x, body := b, subordinate := x.subordinate,
   finalLexeme := if x.lemma = "catur" then .catur else .other,
   result := nam}

def insert (x : Input) (b : Stem) :=
  if x.lemma = "tri" then Augments.basicRun (request x b)
  else Augments.numeralRun (request x b)

def accepted (x : Input) := (proposals x).filter (insert x)

-- connects: Panini.Certified.NasalPositions | Panini.Certified.Augments | accepted_iff | The genitive plural traya replacement feeds the short-vowel test, while principal catur takes the named nuṭ route without replacement.
theorem accepted_iff (x : Input) (b : Stem) :
    b ∈ accepted x ↔ x.cas = some .gen ∧ x.subordinate = false ∧
      ((Three x ∧ b = traya) ∨ (Four x ∧ b = four)) := by
  rw [accepted,List.mem_filter,proposals_iff]
  constructor
  · rintro ⟨⟨h,su,ca,rfl⟩|⟨h,rfl⟩,p⟩
    · exact ⟨ca,su,.inl ⟨h,rfl⟩⟩
    · have ne : x.lemma ≠ "tri" := by rw [h.1]; decide
      rw [insert,if_neg ne,Augments.exactNumeralNut.iff_spec] at p
      exact ⟨((slot_iff x).mp p.1).1,p.2.2.1,.inr ⟨h,rfl⟩⟩
  · rintro ⟨ca,su,⟨h,rfl⟩|⟨h,rfl⟩⟩
    · refine ⟨.inl ⟨h,su,ca,rfl⟩,?_⟩
      rw [insert,if_pos h.1,Augments.exactBasicNut.iff_spec]
      exact ⟨(slot_iff x).mpr ⟨ca,by rw [h.2.2]; decide⟩,by simp [request],
        .inl ⟨[t,r,a,y],a,rfl,by decide⟩,rfl⟩
    · refine ⟨.inr ⟨h,rfl⟩,?_⟩
      have ne : x.lemma ≠ "tri" := by rw [h.1]; decide
      rw [insert,if_neg ne,Augments.exactNumeralNut.iff_spec]
      exact ⟨(slot_iff x).mpr ⟨ca,by rw [h.2.2]; decide⟩,
        .inr (by simp [request,h.1]),su,rfl⟩

structure Joint where
  lemma : String
  stem : Stem
  ending : Stem
  deriving DecidableEq, Repr

def threeJoint : Joint := ⟨"tri",traya,[n,aa,m]⟩
def fourJoint : Joint := ⟨"catur",four,[n,aa,m]⟩
def Ready (j : Joint) := j = threeJoint ∨ j = fourJoint

def joints (x : Input) : List Joint :=
  (accepted x).map fun b => ⟨x.lemma,b,(request x b).result⟩

def Attached (x : Input) (j : Joint) :=
  x.cas = some .gen ∧ x.subordinate = false ∧
    ((Three x ∧ j = threeJoint) ∨ (Four x ∧ j = fourJoint))

theorem joints_iff (x : Input) (j : Joint) : j ∈ joints x ↔ Attached x j := by
  simp only [joints,List.mem_map,accepted_iff]
  constructor
  · rintro ⟨_,⟨hc,hs,⟨h,rfl⟩|⟨h,rfl⟩⟩,rfl⟩
    · exact ⟨hc,hs,.inl ⟨h,by simp [request,h.1,threeJoint,nam,bare]⟩⟩
    · exact ⟨hc,hs,.inr ⟨h,by simp [request,h.1,fourJoint,nam,bare]⟩⟩
  · rintro ⟨hc,hs,⟨h,rfl⟩|⟨h,rfl⟩⟩
    · exact ⟨traya,⟨hc,hs,.inl ⟨h,rfl⟩⟩,by simp [request,h.1,threeJoint,nam,bare]⟩
    · exact ⟨four,⟨hc,hs,.inr ⟨h,rfl⟩⟩,by simp [request,h.1,fourJoint,nam,bare]⟩

theorem ready {x : Input} {j : Joint} (h : Attached x j) : Ready j :=
  h.2.2.imp And.right And.right

/-- SLP1 on the reachable alphabet. The fallback is outside this lexicon. -/
def code : Phone → Char
  | .listed .t => 't' | .listed .r => 'r' | .listed .i => 'i'
  | .listed .a => 'a' | .listed .c => 'c' | .listed .u => 'u'
  | .listed .y => 'y' | .listed .n => 'n' | .aa => 'A'
  | .listed .m => 'm' | .listed .«ṇ» => 'R' | _ => '?'

def longer (j : Joint) : Stem := j.stem.dropLast ++ [aa]

def quantity (j : Joint) : StemLength.Nominal :=
  {stem := ⟨j.stem.dropLast.map code,code (j.stem.getLast?.getD (listed m)),[],
            (longer j).map code⟩,
   ending := if j.ending == nam then .nam else .bareAm}

def grade (j : Joint) : Stem :=
  if StemLength.namRun (quantity j) then longer j else j.stem

def Graded (j : Joint) (s : Stem) :=
  (j = threeJoint ∧ s = longTraya) ∨ (j = fourJoint ∧ s = four)

/-- Of the two augmented boundaries only the new a of traya lengthens before nām. -/
theorem grade_iff (j : Joint) (s : Stem) (h : Ready j) :
    s = grade j ↔ Graded j s := by
  have ne : threeJoint ≠ fourJoint := by decide
  rcases h with rfl | rfl
  · have pos : StemLength.Nam (quantity threeJoint) :=
      ⟨rfl,rfl,'A',.inl ⟨rfl,rfl⟩,rfl⟩
    rw [grade,if_pos ((StemLength.exactNam.iff_spec _).mpr pos)]
    simp only [Graded,ne,not_false_eq_true,false_and,or_false,true_and]
    rfl
  · have neg : ¬ StemLength.Nam (quantity fourJoint) := by
      rintro ⟨_,_,v,hl,_⟩
      change StemLength.Length 'r' v at hl
      simp [StemLength.Length] at hl
    rw [grade,if_neg (mt (StemLength.exactNam.iff_spec _).mp neg)]
    simp [Graded,Ne.symm ne]
    <;> rfl

def form (j : Joint) (s : Stem) : AccentBases.Form :=
  {base := String.mk (s.map code), ending := String.mk (j.ending.map code),
   citation := j.lemma, caseNo := 6}

def contour (j : Joint) (s : Stem) : B132.Pattern :=
  let f := form j s
  (B130.place .acute (AccentBases.seats f.base).length (AccentBases.word f)).map
    AccentBases.readTone

def finalTier : B132.Pattern := [.low,.low,.udatta]

/-- The only ending vowel is the third nucleus. The intervening nasal
makes the ending consonant-initial, but neither jhal exception applies. -/
private theorem accent_on (f : AccentBases.Form)
    (he : f.ending = "nAm") (hc : f.caseNo = 6)
    (hl : f.citation = "tri" ∨ f.citation = "catur")
    (hw : B132.nuclei f.base = 2) (hk : f.key = "") (p : B132.Pattern) :
    AccentBases.numberPriority ⟨f,p⟩ = true ↔ p = finalTier := by
  have hn : AccentBases.Numeral f := .inr hl
  have hs : AccentBases.Sup f := by simp [AccentBases.Sup,hc]
  have ho : ∃ c rest, f.ending.toList = c :: rest ∧
      c ∈ "JBGQDjbgqdKPCWTcwtkpSzshyvrlYmNRn".toList :=
    ⟨'n',['A','m'],by rw [he]; rfl,by decide⟩
  have he8 : AccentBases.longEight f = false := by
    simp [AccentBases.longEight,hk]
  have hnj : AccentBases.onset f AccentBases.jhal = false := by
    unfold AccentBases.onset
    rw [he]
    rfl
  have hpen : AccentBases.longNumber f = false := by
    simp [AccentBases.longNumber,hnj]
  have hw' : AccentBases.size f = 3 := by rw [AccentBases.size,hw,he]; rfl
  simp only [AccentBases.numberPriority,he8,hpen,Bool.false_eq_true,if_false,
    AccentBases.exactNumbers.iff_spec,AccentBases.AfterNumber,hs,hn,ho,
    AccentBases.EndingHigh,AccentBases.Ult,AccentBases.Peak,hw',true_and]
  rw [he]
  exact and_iff_right (by decide) |>.trans (and_iff_right (by decide))

/-- Only the final pattern survives number priority on the actual nuṭ-bearing ending. -/
theorem accent_iff (j : Joint) (s : Stem) (h : Graded j s) (p : B132.Pattern) :
    AccentBases.numberPriority ⟨form j s,p⟩ = true ↔ p = finalTier := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact accent_on _ rfl rfl (.inl rfl) rfl rfl _
  · exact accent_on _ rfl rfl (.inr rfl) rfl rfl _

def letter : Phone → ClusterChanges.Letter
  | .listed x => ClusterChanges.lit x
  | .aa => .plain .aa | .ii => .plain .ii | .uu => .plain .uu | .rr => .plain .rr

/-- Read from the actual r to the first sound of the now augmented ending.
No word break is introduced internally. The gap keeps the quantity of ā. -/
def span (j : Joint) (s : Stem) (target : Sound) : ClusterChanges.Local :=
  let tail := s.dropWhile (· != listed r)
  let src := letter (tail.head?.getD (listed m))
  let w := ClusterChanges.propose src (tail.tail.map letter) target
  ⟨{w with target := letter (j.ending.head?.getD (listed m))},0,0⟩

def turns (j : Joint) (s : Stem) (target : Sound) :=
  let q := span j s target
  ClusterChanges.adjacent q || ClusterChanges.separated q

private theorem turn_spec (q : ClusterChanges.Local) :
    (ClusterChanges.adjacent q || ClusterChanges.separated q) = true ↔
    ClusterChanges.AdjacentSpec q ∨ ClusterChanges.SeparatedSpec q := by
  rw [Bool.or_eq_true,ClusterChanges.exactAdjacent.iff_spec,
    ClusterChanges.exactSeparated.iff_spec]

/-- Scan across a-y-ā or directly after r, targeting the initial dental of nām. -/
theorem turns_iff (j : Joint) (s : Stem) (h : Graded j s) (target : Sound) :
    turns j s target = true ↔ target = .«ṇ» := by
  unfold turns
  rw [turn_spec]
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · constructor
    · rintro (h | h)
      · have gap : (span threeJoint longTraya target).w.gap ≠ [] := by
          change [ClusterChanges.Unit.segment (ClusterChanges.lit a),
            .segment (ClusterChanges.lit y),.segment (.plain .aa)] ≠ []
          decide
        exact (gap h.2.2.2.2.1).elim
      · have e := congrArg List.getLast? h.2.2.2
        change some (ClusterChanges.lit target) = some (ClusterChanges.lit .«ṇ») at e
        simpa [ClusterChanges.lit] using e
    · rintro rfl
      exact .inr ⟨(ClusterChanges.sound_iff _).mp (by decide),rfl,by decide,rfl⟩
  · constructor
    · rintro (h | h)
      · have e := congrArg List.getLast? h.2.2.2.2.2
        change some (ClusterChanges.lit target) = some (ClusterChanges.lit .«ṇ») at e
        simpa [ClusterChanges.lit] using e
      · exact (h.2.2.1 rfl).elim
    · rintro rfl
      exact .inl ⟨rfl,.inl rfl,rfl,rfl,rfl,rfl⟩

structure Word where
  sounds : Stem
  tones : B132.Pattern
  deriving DecidableEq, Repr

def finish (j : Joint) : List (Stem × Word) :=
  let s := grade j
  let p := contour j s
  if AccentBases.numberPriority ⟨form j s,p⟩ && turns j s .«ṇ» then
    [(s,⟨s ++ listed .«ṇ» :: j.ending.tail,p⟩)]
  else []

def Written (s : Stem) : Word := ⟨s ++ ([«ṇ»,aa,m] : Stem),finalTier⟩

private theorem one_finish (j : Joint) (h : Ready j) :
    finish j = [(grade j,Written (grade j))] := by
  have hg := (grade_iff j _ h).mp rfl
  have hp : contour j (grade j) = finalTier := by
    generalize grade j = s at hg ⊢
    rcases hg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
  have he : j.ending.tail = bare := by rcases h with rfl|rfl <;> rfl
  have ha := (accent_iff j _ hg _).mpr hp
  have ht := (turns_iff j _ hg _).mpr rfl
  rw [hp] at ha
  simp [finish,ha,ht,he,hp,Written,bare]

-- connects: Panini.Certified.StemLength | Panini.Certified.ClusterChanges | finish_iff | Scan the lengthened stem or the retained r-final stem for the path to the first sound of the ending.
theorem finish_iff (j : Joint) (s : Stem) (o : Word) (h : Ready j) :
    (s,o) ∈ finish j ↔ Graded j s ∧ o = Written s := by
  rw [one_finish j h,List.mem_singleton,Prod.mk.injEq,← grade_iff j s h]
  constructor <;> rintro ⟨rfl,h'⟩ <;> exact ⟨rfl,h'⟩

abbrev Trace := Joint × Stem
def runs (x : Input) : List (Trace × Word) :=
  (joints x).flatMap fun j => (finish j).map fun (st,out) => ((j,st),out)

def History (x : Input) (path : Trace) (o : Word) :=
  Attached x path.1 ∧ Graded path.1 path.2 ∧ o = Written path.2

-- connects: Panini.Whole.Attachment | Panini.Certified.NasalPositions | sound_complete | Recover the exact live plural, citation and cardinal evidence as well as the changed stem and full output from any run, and conversely.
-- connects: Panini.Certified.Augments | Panini.Certified.ClusterChanges | sound_complete | An actual nuṭ on a live ending passes the word-internal test at the correct distance from r.
theorem sound_complete (x : Input) (path : Trace) (o : Word) :
    (path,o) ∈ runs x ↔ History x path o := by
  obtain ⟨j,s⟩ := path
  simp only [runs,List.mem_flatMap,joints_iff,List.mem_map,Prod.exists,Prod.mk.injEq]
  constructor
  · rintro ⟨_,hj,_,_,hf,⟨rfl,rfl⟩,rfl⟩
    exact ⟨hj,(finish_iff _ _ _ (ready hj)).mp hf⟩
  · rintro ⟨hj,hs,ho⟩
    exact ⟨j,hj,s,o,(finish_iff _ _ _ (ready hj)).mpr ⟨hs,ho⟩,⟨rfl,rfl⟩,rfl⟩

-- connects: Panini.Certified.Augments | Panini.Certified.StemLength | continuation | Every admitted nasal augment continues through the applicable grade to a complete history.
theorem continuation (x : Input) (j : Joint) (h : j ∈ joints x) :
    ((j,grade j),Written (grade j)) ∈ runs x := by
  have hj := (joints_iff x j).mp h
  exact (sound_complete _ _ _).mpr ⟨hj,(grade_iff j _ (ready hj)).mp rfl,rfl⟩

def machine : Pass Input Trace Word where
  accepts := Domain
  allows := History
  run := runs
  checked := sound_complete
  progress := by
    intro x
    constructor
    · rintro ⟨hc,hs,ht|hf⟩
      · exact ⟨(threeJoint,longTraya),Written longTraya,
          ⟨hc,hs,.inl ⟨ht,rfl⟩⟩,.inl ⟨rfl,rfl⟩,rfl⟩
      · exact ⟨(fourJoint,four),Written four,
          ⟨hc,hs,.inr ⟨hf,rfl⟩⟩,.inr ⟨rfl,rfl⟩,rfl⟩
    · rintro ⟨_,_,⟨hc,hs,hw⟩,_⟩
      exact ⟨hc,hs,hw.imp And.left And.left⟩

theorem progress (x : Input) : runs x ≠ [] ↔ Domain x := (machine.productive x).symm

def Reading (x : Input) (o : Word) :=
  x.cas = some .gen ∧ x.subordinate = false ∧
    ((Three x ∧ o = ⟨[t,r,a,y,aa,«ṇ»,aa,m],[.low,.low,.udatta]⟩) ∨
     (Four x ∧ o = ⟨[c,a,t,u,r,«ṇ»,aa,m],[.low,.low,.udatta]⟩))

-- connects: Panini.Certified.NasalPositions | Panini.Certified.AccentBases | words_iff | Forget the trace and recover a closed characterization of both numeral words and their unique udātta tier.
theorem words_iff (x : Input) (o : Word) : o ∈ machine.outputs x ↔ Reading x o := by
  rw [machine.realizes]
  change (∃ path, History x path o) ↔ _
  constructor
  · rintro ⟨⟨j,s⟩,⟨hc,hs,hj⟩,hg,ho⟩
    change Graded j s at hg
    change o = Written s at ho
    rcases hj with ⟨ht,h⟩ | ⟨hf,h⟩
    · change j = threeJoint at h
      subst j
      rcases hg with ⟨_,rfl⟩ | ⟨e,_⟩
      · exact ⟨hc,hs,.inl ⟨ht,ho⟩⟩
      · exact (absurd e (by decide))
    · change j = fourJoint at h
      subst j
      rcases hg with ⟨e,_⟩ | ⟨_,rfl⟩
      · exact (absurd e (by decide))
      · exact ⟨hc,hs,.inr ⟨hf,ho⟩⟩
  · rintro ⟨hc,hs,⟨ht,rfl⟩ | ⟨hf,rfl⟩⟩
    · exact ⟨(threeJoint,longTraya),⟨hc,hs,.inl ⟨ht,rfl⟩⟩,.inl ⟨rfl,rfl⟩,rfl⟩
    · exact ⟨(fourJoint,four),⟨hc,hs,.inr ⟨hf,rfl⟩⟩,.inr ⟨rfl,rfl⟩,rfl⟩

/-- Acyclic stages, structural list traversals only. Neither lexical
analysis branches. No search fuel or bound on proposed input sounds. -/
theorem bounded (x : Input) : (runs x).length ≤ 1 := by
  have hj : (joints x).length ≤ 1 := by
    rw [joints,List.length_map]
    apply Nat.le_trans (List.length_filter_le _ _)
    unfold proposals
    split
    · split
      · unfold NasalPositions.traya
        split <;> simp
      · simp
    · split <;> simp
  unfold runs
  cases he : joints x with
  | nil => simp
  | cons j js =>
    rw [he] at hj
    have hz : js = [] := by simpa using hj
    have hr := ready ((joints_iff x j).mp (by rw [he]; simp))
    simp [hz,one_finish j hr]

theorem unique_run (x : Input) (hx : Domain x) : (runs x).length = 1 := by
  have hi := bounded x
  have lo : (runs x).length ≠ 0 := fun e =>
    (progress x).mpr hx (List.length_eq_zero_iff.mp e)
  omega

def sample3 : Input := ⟨"tri",tri,3,some .gen,false⟩
def sample4 : Input := ⟨"catur",four,4,some .gen,false⟩

theorem examples :
    runs sample3 = [((threeJoint,longTraya),Written longTraya)] ∧
    runs sample4 = [((fourJoint,four),Written four)] := by
  constructor <;> rfl

theorem controls :
    runs {sample3 with count := 2} = [] ∧
    runs {sample3 with count := 4} = [] ∧
    runs {sample3 with cas := some .loc} = [] ∧
    runs {sample4 with cas := none} = [] ∧
    runs {sample4 with subordinate := true} = [] ∧
    runs {sample4 with stem := tri} = [] := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Holding citation and stem fixed, unaugmented ām supplies neither
the trigger for length nor the consonantal onset nor a dental target. -/
theorem bare_control :
    let j := {threeJoint with ending := bare}
    grade j = traya ∧
    AccentBases.numberPriority ⟨form j traya,finalTier⟩ = false ∧
    turns j traya .«ṇ» = false ∧ finish j = [] := by decide

end Panini.Whole.CountNum
