import Panini.Whole.TimeUnit
import Panini.Whole.FieldUse
import Panini.Whole.Occasion
import Panini.Whole.Nominal
import Panini.Certified.Sandhi
import Panini.Certified.StemElisions
import Panini.Certified.VerbAlternation

/-!
# A day or two, from the governed expression to the nominative at pause

TimeUnit leaves its ahan plans unspelled. We take ordinary temporal ahan
alone or in a parsed taddhitārtha dvigu with dvi, without prior ṭac.
This excludes the collective dvyaha of 5.4.89 and the alternative
ahna substitution of EndingDay. InheritLoss concerns a different,
sup-final ahan. No special ritual, collective meaning, analysis of
the numeral, feminine, pitch or external junction. Gender of the
referent and the temporal reading are supplied. The governing case
of the period is distinct from the nominative of the derivative.

* Kāśikā at 5.1.87 gives dvyahīnaḥ and dvaiyahnikaḥ. Nyāsa points
  to 6.4.145 and 7.3.3. Follow Bālamanoramā's no-ṭac analysis of
  the dvigu and the a-loss reading of the ṭhañ branch there.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.87.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.80.htm
* Kāśikā at 6.4.145 contrasts dvyahīnaḥ with āhnikam. Bālamanoramā
  explicitly uses ṭhañ and a-loss in the latter. These three forms
  are cited. The other gender and frame combinations are predictions.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.145.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.134.htm
* Retain affix identity through kh → īn and ṭh → ik. The initial
  grade target is the entire joined base. Unlike second-member
  grading of dvyāśītika, the y of dvy belongs to that target.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.50.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.3.htm

The two marker analyses are fixed lexical data. Internal segments
use SLP1 and the nominal interface uses IAST. We record both the
immediate ṭi decision and the actual input to grade. Editing the
end of ahan leaves the initial a in place for the joined contact.
-/

namespace Panini.Whole.DayLoss

open Certified
open Batch.B099 (Frame Vibhakti Plan)
open Grammar.Paradigm (Gender)

inductive Period where
  | bare | two
  deriving DecidableEq, Repr

structure Input where
  period : Period
  frame : Frame
  source : Vibhakti
  gender : Gender
  temporal : Bool := true

inductive Suffix where
  | kha | thanj
  deriving DecidableEq, Repr

def plan : Suffix → Plan
  | .kha => .overt .kha
  | .thanj => .overt .thanj

def query (x : Input) : TimeUnit.Input :=
  ⟨.ahan, if x.period = .two then some "dvi" else none, x.frame, x.source, x.temporal⟩

def Domain (x : Input) :=
  x.temporal = true ∧ ((x.frame = .accomplished ∧ x.source = .instr) ∨
    ((∃ s, x.frame = .during s) ∧ x.source = .acc))

def Offered (x : Input) (a : Suffix) :=
  Domain x ∧ (a = .thanj ∨ x.period = .two)

theorem offer_iff (x : Input) (a : Suffix) :
    plan a ∈ TimeUnit.plans (query x) ↔ Offered x a := by
  rw [TimeUnit.plans_iff]
  change (Domain x ∧ TimeUnit.Licensed (query x) (plan a)) ↔ _
  cases a <;> cases h : x.period <;>
    simp [TimeUnit.Licensed,query,TimeUnit.Extra,plan,Offered,h]

/-- The two probes cover even the unprojected upstream plan type. -/
theorem exhaustive (x : Input) (p : Plan) (h : p ∈ TimeUnit.plans (query x)) :
    ∃ a, p = plan a ∧ Offered x a := by
  have z := ((TimeUnit.plans_iff _ _).mp h).2
  change (_ ∧ _ ∧ p = .overt .kha) ∨ p = .overt .thanj at z
  rcases z with ⟨_,_,rfl⟩ | rfl
  · exact ⟨.kha,rfl,(offer_iff x .kha).mp h⟩
  · exact ⟨.thanj,rfl,(offer_iff x .thanj).mp h⟩

def choices (x : Input) :=
  let ps := TimeUnit.plans (query x)
  [Suffix.kha,.thanj].filter fun a => ps.contains (plan a)

theorem choices_iff (x : Input) (a : Suffix) : a ∈ choices x ↔ Offered x a := by
  have both : a ∈ [Suffix.kha,.thanj] := by cases a <;> decide
  simp only [choices,List.mem_filter,both,List.contains_iff_mem,offer_iff,true_and]

abbrev Text := List Char

def exposed : Suffix → Text
  | .kha => FieldUse.expose .kha
  | .thanj => Occasion.expose 'n' .than

def ending : Suffix → Text
  | .kha => ['I','n','a']
  | .thanj => ['i','k','a']

theorem exposed_eq (a : Suffix) : exposed a = ending a := by
  symm
  cases a with
  | kha =>
    apply (FieldUse.expose_iff _ _).mpr
    exact .inl ⟨rfl,by decide,['a'],.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
  | thanj =>
    apply (Occasion.expose_iff 'n' .than ['i','k','a']).mpr
    exact .inr ⟨by simp [Occasion.Short],rfl⟩

def edge (p : Period) (a : Suffix) : Bases.Edge :=
  let start : Sound := if (exposed a).head? ∈ [some 'i',some 'I'] then .i else .k
  let s : Bases.Suffix :=
    {family := .afterSupThroughKap (if a = .kha then "kha" else "ṭhañ"),
     onset := start, markers := if a = .kha then [] else [.«ñ»]}
  ⟨(if p = .two then [.d,.v,.y] else []) ++ [.a,.h,.a,.n],some s,.bha⟩

def bha (p : Period) (a : Suffix) := Bases.classify Bases.bha (edge p a)

-- connects: Panini.Whole.FieldUse | Panini.Whole.Occasion | both_bha | The two distinct substitutions both expose an i-class vowel after ahan, even though one is a long vowel.
theorem both_bha (p : Period) (a : Suffix) : bha p a = true := by
  rw [bha,Bases.exactBha.iff_spec,edge,exposed_eq]
  cases a <;>
    exact ⟨_,rfl,⟨.inr ⟨_,rfl⟩,rfl⟩,by decide,.inr (by decide),rfl⟩

def following (a : Suffix) : StemEndings.Next :=
  {tag := if a = .kha then .kha else .any,exposed := exposed a}

def general (p : Period) (a : Suffix) : StemEndings.Junction :=
  ⟨bha p a,['a','h','a'],'n',following a,['a','h']⟩

def localSite (p : Period) (a : Suffix) (out : Text) : StemEndings.Member :=
  ⟨bha p a,if p = .two then ['d','v','i'] else [],"ahan".toList,following a,out⟩

theorem proposed (p : Period) (a : Suffix) :
    StemEndings.nasalCut (general p a) = true := by
  rw [StemEndings.exactNasalCut.iff_spec,general,both_bha]
  exact ⟨rfl,rfl,rfl,'a',['n'],rfl,by decide,by decide⟩

theorem restriction (p : Period) (a : Suffix) (cs : Text) :
    StemEndings.dayCut (localSite p a cs) = true ↔
      cs = if a = .kha then "ah".toList else "ahan".toList := by
  rw [StemEndings.exactDays.iff_spec,StemEndings.DayCut,localSite,both_bha]
  cases a <;> simp [following,StemEndings.w]

def afterTi (p : Period) (a : Suffix) : Text :=
  let g := general p a
  if StemEndings.nasalCut g && StemEndings.dayCut (localSite p a g.out) then g.out
  else if StemEndings.dayCut (localSite p a "ahan".toList) then "ahan".toList
  else []

theorem ti_eq (p : Period) (a : Suffix) :
    afterTi p a = (if a = .kha then "ah".toList else "ahan".toList) := by
  unfold afterTi
  dsimp only
  rw [proposed,Bool.true_and]
  simp only [restriction,general]
  cases a <;> decide

/-- Inspect the surviving final two sounds. A clipped ah cannot
be treated as the input an for a second deletion. -/
def weak (p : Period) (a : Suffix) (cs : Text) : StemElisions.An :=
  let left := cs.dropLast.dropLast
  let n := cs.getLast?.getD '?'
  {left := left,penult := cs.dropLast.getLast?.getD '?',last := n,
   bha := bha p a,following := {sounds := exposed a,marks := if a = .thanj then ['Y'] else []},
   out := left ++ [n]}

def member (p : Period) (a : Suffix) : Text :=
  let cs := afterTi p a
  let q := weak p a cs
  if StemElisions.dropA q then q.out else cs

-- connects: Panini.Certified.StemEndings | Panini.Certified.StemElisions | member_eq | The restriction on whole ṭi loss determines whether the narrower a-loss still has an an to edit.
theorem member_eq (p : Period) (a : Suffix) :
    member p a = (if a = .kha then "ah".toList else "ahn".toList) := by
  unfold member
  dsimp only
  simp only [StemElisions.exactDropA.iff_spec,StemElisions.DropA,StemElisions.AnTest,
    ti_eq,weak,both_bha]
  cases a <;> decide

def contact : Sandhi.Window :=
  ⟨Sandhi.basic .i,Sandhi.basic .a,true,[Sandhi.basic .y,Sandhi.basic .a]⟩

def onset (p : Period) : Text :=
  if p = .bare then []
  else if Sandhi.beforeVowel Sandhi.yan contact then ['d','v','y'] else ['d','v','i']

theorem onset_eq (p : Period) : onset p = if p = .two then "dvy".toList else [] := by
  have y : Sandhi.beforeVowel Sandhi.yan contact = true := by
    rw [Sandhi.exactGlide.iff_spec]
    exact ⟨rfl,.inl (by decide),.i,[Sandhi.basic .y],rfl,by decide,rfl⟩
  cases p <;> simp [onset,y] <;> rfl

def focus (p : Period) (a : Suffix) : VrddhiBases.Member :=
  ⟨onset p,.a,(member p a).tail⟩

theorem focus_word (p : Period) (a : Suffix) :
    VrddhiBases.Word (focus p a) = onset p ++ member p a := by
  rw [VrddhiBases.Word,focus,member_eq]
  cases a <;> rfl

def ordinary (p : Period) (a : Suffix) : VerbAlternation.Site :=
  let v := focus p a
  {left := v.onset,trial := VrddhiBases.sound v.vowel,right := v.rest,
   a := {cls := .taddhita,text := exposed a,marks := if a = .thanj then [.ny] else []},
   out := VrddhiBases.render true v}

def special (p : Period) (a : Suffix) : VrddhiBases.Focus :=
  let v := focus p a
  {target := v,padaBreak := p == .two,
   affix := if a = .thanj then ⟨.taddhita,['Y'],"WaY"⟩ else ⟨.taddhita,[],"Ka"⟩,
   out := (VrddhiBases.aic v).getD (VrddhiBases.Word v)}

theorem prospect (p : Period) (a : Suffix) :
    VerbAlternation.initialRun (ordinary p a) = true ↔ a = .thanj := by
  rw [VerbAlternation.exactInitial.iff_spec,VerbAlternation.Initial,
    VerbAlternation.First,← VerbAlternation.raiseSite_iff]
  simp only [ordinary,focus,onset_eq,member_eq,← VerbAlternation.marked_iff]
  cases p <;> cases a <;> decide

theorem intervenes (p : Period) (a : Suffix) :
    VrddhiBases.glideRun (special p a) = true ↔ p = .two ∧ a = .thanj := by
  rw [VrddhiBases.exactGlide.iff_spec,VrddhiBases.Glide]
  simp only [special,focus,onset_eq,member_eq,← VrddhiBases.aic_iff,
    List.nil_append,List.append_nil,exists_eq_right',← VrddhiBases.marked_iff]
  cases p <;> cases a <;> decide

def graded (p : Period) (a : Suffix) :=
  let r := ordinary p a
  let g := special p a
  if VerbAlternation.initialRun r then
    if VrddhiBases.glideRun g then g.out else r.out
  else VrddhiBases.Word (focus p a)

/-- Independent segment constraints. The n here is from ahan,
never the n of the following īna. -/
def base (p : Period) (a : Suffix) : Text :=
  (if p = .two then
     if a = .thanj then ['d','v','E','y'] else ['d','v','y']
   else []) ++
  [if p = .bare ∧ a = .thanj then 'A' else 'a','h'] ++
  (if a = .thanj then ['n'] else [])

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.VrddhiBases | grade_eq | Only a marked suffix creates a first-vowel target. The dvi glide then redirects that grade to pre-y ai.
theorem grade_eq (p : Period) (a : Suffix) : graded p a = base p a := by
  unfold graded
  dsimp only
  simp only [prospect,intervenes]
  simp only [focus_word,ordinary,special,focus,onset_eq,member_eq]
  cases p <;> cases a <;> rfl

def iast (cs : Text) : String := String.mk (cs.flatMap fun
  | 'I' => ['ī']
  | 'A' => ['ā']
  | 'E' => ['a','i']
  | c => [c])

def pause : Gender → String
  | .masc => "ḥ"
  | .neuter => "m"

structure Trace where
  affix : Suffix
  ti : Text
  beforeGrade : Text
  gradedBase : Text
  body : Text
  deriving DecidableEq, Repr

def trace (p : Period) (a : Suffix) : Trace :=
  ⟨a,afterTi p a,member p a,graded p a,exposed a⟩

def decline (g : Gender) (t : Trace) :=
  (Nominal.grammar false).outputs ⟨iast (t.gradedBase ++ t.body),g,.nom,1⟩

def word (p : Period) (a : Suffix) (g : Gender) :=
  iast (base p a ++ ending a) ++ pause g

theorem decline_eq (p : Period) (a : Suffix) (g : Gender) :
    decline g (trace p a) = [word p a g] := by
  simp only [decline,trace,grade_eq,exposed_eq,Nominal.agreement]
  cases p <;> cases a <;> cases g <;> rfl

def run (x : Input) :=
  (choices x).flatMap fun a =>
    let t := trace x.period a
    (decline x.gender t).map (t,·)

def Evidence (x : Input) (t : Trace) (w : String) :=
  Offered x t.affix ∧
  t.ti = (if t.affix = .kha then "ah".toList else "ahan".toList) ∧
  t.beforeGrade = (if t.affix = .kha then "ah".toList else "ahn".toList) ∧
  t.gradedBase = base x.period t.affix ∧ t.body = ending t.affix ∧
  w = iast (t.gradedBase ++ t.body) ++ pause x.gender

theorem run_eq (x : Input) :
    run x = (choices x).map fun a => (trace x.period a,word x.period a x.gender) := by
  unfold run
  induction choices x with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,ih]
    simp only [decline_eq,List.map_singleton,List.singleton_append,List.map_cons,List.map_nil]

-- connects: Panini.Whole.TimeUnit | Panini.Certified.StemEndings | history_iff | The governed day plan decides whether the full nasal cut survives the day restriction and preserves the intermediate word.
-- connects: Panini.Certified.StemElisions | Panini.Whole.Nominal | history_iff | Follow a retained n or a clipped ah into the finished singular with its actual suffix.
theorem history_iff (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Evidence x t w := by
  rw [run_eq,List.mem_map]
  constructor
  · rintro ⟨a,h,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    refine ⟨(choices_iff x a).mp h,ti_eq _ _,member_eq _ _,grade_eq _ _,exposed_eq _,?_⟩
    simp only [trace,grade_eq,exposed_eq,word]
  · rintro ⟨h,b,c,d,f,rfl⟩
    refine ⟨t.affix,(choices_iff x _).mpr h,?_⟩
    have ht : trace x.period t.affix = t := by
      unfold trace
      rw [ti_eq,member_eq,grade_eq,exposed_eq,← b,← c,← d,← f]
    rw [ht,word,← d,← f]

def grammar : Pass Input Trace String where
  accepts := Domain
  allows := Evidence
  run := run
  checked := history_iff
  progress x := by
    constructor
    · intro h
      let a := Suffix.thanj
      exact ⟨trace x.period a,word x.period a x.gender,(history_iff _ _ _).mp
        (by rw [run_eq]; exact List.mem_map.mpr ⟨a,(choices_iff x a).mpr ⟨h,.inl rfl⟩,rfl⟩)⟩
    · rintro ⟨_,_,h,_⟩
      exact h.1

theorem progress (x : Input) : Domain x ↔ run x ≠ [] := grammar.productive x

/-- The selected alternatives survive one for one. The only search
after the finite TimeUnit pass uses two probes, then a fixed number
of substitutions and a total call to the nominative paradigm. -/
theorem bound (x : Input) : (run x).length ≤ 2 := by
  rw [run_eq,List.length_map]
  exact List.length_filter_le _ _

theorem survives (x : Input) (a : Suffix) :
    (trace x.period a,word x.period a x.gender) ∈ run x ↔
      plan a ∈ TimeUnit.plans (query x) := by
  rw [offer_iff,history_iff]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h,ti_eq _ _,member_eq _ _,grade_eq _ _,exposed_eq _,
      by simp only [word,trace,grade_eq,exposed_eq]⟩

/-- On actual histories the n in the base and the n in the suffix
are mutually exclusive. Their positions distinguish the two sources
even though both finished stems have an n. -/
theorem nasal_origin {x : Input} {t : Trace} {w : String} (h : (t,w) ∈ run x) :
    ('n' ∈ t.gradedBase ↔ t.affix = .thanj) ∧
    ('n' ∈ t.body ↔ t.affix = .kha) ∧
    ('n' ∈ t.body → x.period = .two) := by
  obtain ⟨⟨_,ha⟩,_,_,b,e,_⟩ := (history_iff _ _ _).mp h
  rw [b,e]
  cases q : t.affix <;> cases r : x.period <;> simp [q,r,base,ending] at ha ⊢

def Reading (x : Input) (w : String) :=
  Domain x ∧
    ((x.period = .two ∧
       (w = "dvyahīna" ++ pause x.gender ∨ w = "dvaiyahnika" ++ pause x.gender)) ∨
     (x.period = .bare ∧ w = "āhnika" ++ pause x.gender))

-- connects: Panini.Whole.TimeUnit | Panini.Whole.Nominal | complete | Invert the paused forms back to bare or two-day interpretations with the proper governing case.
theorem complete (x : Input) (w : String) : w ∈ grammar.outputs x ↔ Reading x w := by
  change w ∈ (run x).map Prod.snd ↔ _
  rw [run_eq,List.map_map,List.mem_map]
  simp only [Function.comp_apply,choices_iff,Offered]
  constructor
  · rintro ⟨a,⟨h,ha⟩,rfl⟩
    refine ⟨h,?_⟩
    cases hp : x.period <;> cases a <;> simp [hp] at ha ⊢
    · rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro ⟨d,⟨h,rfl|rfl⟩ | ⟨h,rfl⟩⟩
    · exact ⟨.kha,⟨d,.inr h⟩,by rw [h]; rfl⟩
    · exact ⟨.thanj,⟨d,.inl rfl⟩,by rw [h]; rfl⟩
    · exact ⟨.thanj,⟨d,.inl rfl⟩,by rw [h]; rfl⟩

def hired : Input := ⟨.two,.during .hired,.acc,.masc,true⟩
def done : Input := ⟨.bare,.accomplished,.instr,.neuter,true⟩

theorem contrast :
    grammar.outputs hired = ["dvyahīnaḥ","dvaiyahnikaḥ"] ∧
    grammar.outputs done = ["āhnikam"] := by
  change (run hired).map Prod.snd = _ ∧ (run done).map Prod.snd = _
  rw [run_eq,run_eq]
  decide

theorem controls :
    "dvyahnīnaḥ" ∉ grammar.outputs hired ∧
    "dvaiyahikaḥ" ∉ grammar.outputs hired ∧
    "dvyāhnikaḥ" ∉ grammar.outputs hired ∧
    "āhikam" ∉ grammar.outputs done ∧
    grammar.outputs {hired with source := .instr} = [] ∧
    grammar.outputs {done with temporal := false} = [] := by
  rw [contrast.1,contrast.2]
  decide

end Panini.Whole.DayLoss
