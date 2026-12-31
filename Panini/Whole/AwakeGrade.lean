import Panini.Whole.VidWitness
import Panini.Whole.EndingTone
import Panini.Whole.WeakGrade
import Panini.Whole.PerfectGrade
import Panini.Whole.FinalLoss
import Panini.Certified.StemChanges
import Panini.Derivation.LingEndings

/-!
# A change of narrative construction reaches the final ṛ of jāgṛ

An ordinary directly witnessed report of being awake, wholly before
today, one counted agent with at most one associated pronoun. Fixed
unprefixed adādi jāgṛ, kartari parasmaipada, third plural at pause.
The event addressed by each narrative sma is supplied. Exclude other
particles, indirect reports, prohibitions, accent, external contacts and
Vedic variants. Only the finite word is output. The two tenses below
label morphological series. Both readings refer to a past event.

VidWitness excludes the direct past without sma. Here it is precisely
that context that exposes jus. LingEndings.environments supplied the
abhyasta neighbor and EndingTone supplied jāgr-. Here śap-luk and the
lexical designation determine adjacency, the whole replacement takes
priority over editing jh, and the actual ending conditions grade *before*
possible yaṇ. In both series ṅit blocks the jāgṛ-specific license.

Kāśikā 3.2.111 and 119 on wholly non-today past and the extension of
laṭ with sma to direct perception. The controlled change of target
below is a prediction, not a quotation of a sentence with jāgṛ.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.111.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.119.htm
Kāśikā on śap and luk, then Nyāsa 3.4.109 specifically on ajāgaruḥ.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.72.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.6.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.109.htm
Kāśikā 7.1.4 attests jāgrati and ajāgaruḥ, Nyāsa ad loc. derives
the latter by 7.3.83. Kāśikā 7.3.85 explicitly preserves that license.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.83.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.85.htm
For the augment, glide and pausal s via ru
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.15.htm
-/

namespace Panini.Whole.AwakeGrade
open Batch Certified Grammar
open VerbAlternation (Text)

abbrev Input := VidWitness.Input
abbrev Series := WeakGrade.Tense
def jhi := Agreement.make .parasmai .prathama .bahu

def Domain (x : Input) : Prop :=
  Agreement.CertifiedChoice x.actor x.pronoun .parasmai jhi ∧
  x.event ∈ x.seen ∧ Tense.Earlier x.time

def ready (x : Input) :=
  Personal.controller x.actor x.pronoun == some ⟨jhi.person,jhi.number⟩ &&
  x.seen.contains x.event && Tense.imperfect (VidWitness.scene x .lan).toBase

theorem ready_iff (x : Input) : ready x = true ↔ Domain x := by
  rw [ready,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,
    Tense.exactEarlier.iff_spec,Domain,Agreement.controls,and_iff_left (show
      jhi = Agreement.make .parasmai jhi.person jhi.number from rfl)]
  simp only [Tense.ImperfectLaw,VidWitness.scene,and_true,and_assoc]

def series (x : Input) : Series :=
  if VidWitness.exceptionApplies x then .present else .imperfect

def Reading (x : Input) (m : Series) :=
  Domain x ∧ (m = .present ↔ x.event ∈ x.sma)

-- connects: Panini.Whole.VidWitness | Panini.Whole.Agreement | reading_iff | A directly perceived earlier event licenses jhi in the historical present exactly with linked sma.
theorem reading_iff (x : Input) (m : Series) :
    ready x = true ∧ series x = m ↔ Reading x m := by
  rw [ready_iff,Reading]
  apply and_congr_right
  intro d
  by_cases h : x.event ∈ x.sma <;> cases m <;>
    simp [series,VidWitness.exception_iff,d.2.2,h]

def opening : Pass Input Unit Series where
  accepts := Domain
  allows x _ := Reading x
  run x := if ready x then [((),series x)] else []
  checked x t m := by
    cases t
    rw [← reading_iff]
    cases ready x <;> simp [eq_comm]
  progress x := by
    constructor
    · intro h
      exact ⟨(),series x,(reading_iff ..).mp ⟨(ready_iff x).mpr h,rfl⟩⟩
    · exact fun ⟨_,_,h⟩ => h.1

def mode : Series → Absolutives.Mode
  | .present => .lat
  | .imperfect => .lang

def cell (m : Series) : AgreementEndings.Cell :=
  { EndingTone.cell .pl with mode := if m == .present then .lat else .lang }

def designation (m : Series) : Absolutives.Designation :=
  { EndingTone.designation .pl with personal := some (mode m,B063.jhi) }

def sarva (m : Series) := Absolutives.assigns (designation m) .sarvadhatuka

def theme (m : Series) : PastStems.Query :=
  PastStems.trial {
    root := .lex "jāgṛ", gana := .ad, current := none,
    form := .vocalized [.c "j",.v .longA,.c "g"] .rv [],
    next := .other jhi.citation, sarva := sarva m } .sap

def loss (m : Series) : RootChanges.Theme :=
  ⟨if (theme m).x.gana == .ad then .adadi else .other,
    if (theme m).out.slot == .sap then .sap else .other, .luk⟩

def exposed (m : Series) :=
  AgreementEndings.test AgreementEndings.assign ⟨cell m,jhi.citation⟩ &&
  PastStems.run PastStems.sap (theme m) && RootChanges.sapBy .luk (loss m) &&
  EndingTone.recognized (EndingTone.source .wake)

theorem class_ok (m : Series) : sarva m = true :=
  (Absolutives.exactSarva.iff_spec _).mpr ⟨rfl,.inl ⟨_,_,rfl⟩,rfl⟩

-- connects: Panini.Certified.PastStems | Panini.Certified.RootChanges | adjacency | The class sign granted before this tiṅ is the one elided in the adādi entry.
-- connects: Panini.Whole.EndingTone | Panini.Certified.AgreementEndings | adjacency | The lexical abhyasta is exposed to the third plural independently of which series was licensed.
theorem adjacency (m : Series) : exposed m = true := by
  rw [exposed,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    AgreementEndings.exactTing.iff_spec,PastStems.exactSap.iff_spec,
    RootChanges.exactAd.iff_spec,EndingTone.origin_iff]
  refine ⟨⟨⟨?_,?_,?_⟩,⟨rfl,rfl,rfl⟩⟩,?_⟩
  · cases m <;> exact ⟨by decide,rfl⟩
  · exact ⟨⟨class_ok m,rfl⟩,.inl rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨by decide,by decide,rfl,rfl⟩

def replacement (m : Series) : Absolutives.Personal :=
  let text := "jāgṛ".toList
  {mode := mode m, current := some (.original B063.jhi),
   left := if exposed m then [.abhyasta 0] else [.other 0],
   text, result := (text,.jus)}

def liveJh : EndingChanges.Jh :=
  { domain := .active, host := (EndingTone.key .wake).toList,
    status := EndingTone.status .wake, after := ['i'], output := ['a','t','i'] }

inductive Tail where | at | jus
  deriving DecidableEq

def resolve (m : Series) : Option Tail :=
  if Absolutives.generalJus (replacement m) then some .jus
  else if EndingChanges.doubleRun liveJh then some .at else none

def Proper (m : Series) (e : Tail) : Prop :=
  (Absolutives.GeneralSpec (replacement m) ∧ e = .jus) ∨
  (¬ Absolutives.GeneralSpec (replacement m) ∧ EndingChanges.DoubleAt liveJh ∧ e = .at)

theorem grant_iff (m : Series) :
    Absolutives.GeneralSpec (replacement m) ↔ m = .imperfect := by
  constructor
  · intro h
    have t := h.1.1
    cases m <;> simp [replacement,mode] at t ⊢
  · rintro rfl
    refine ⟨⟨.inl rfl,.inr (.inl ⟨0,[],?_⟩)⟩,rfl,rfl,rfl⟩
    simp [replacement,adjacency]

def winner : Series → Tail
  | .present => .at
  | .imperfect => .jus

-- connects: Panini.Certified.Absolutives | Panini.Certified.EndingChanges | priority | Both raw operations have grounds in laṅ. The whole replacement removes the site of at.
theorem priority (m : Series) (e : Tail) :
    (resolve m = some e ↔ Proper m e) ∧ (Proper m e ↔ e = winner m) := by
  have raw : EndingChanges.DoubleAt liveJh :=
    ⟨⟨rfl,.inl rfl⟩,⟨rfl,.inr rfl⟩,rfl⟩
  cases m <;> simp [resolve,Absolutives.exactGeneralJus.iff_spec,
    EndingChanges.exactDouble.iff_spec,Proper,grant_iff,raw,winner,eq_comm]

def body : Tail → Text
  | .at => liveJh.output
  | .jus => Derivation.LingEndings.jus

def transmitted (m : Series) (e : Tail) : Retention.Request :=
  {left := [some ⟨.other,.j,[.a,.g,.«ṛ»],.other⟩],suffix := .other,
   front := .ordinary (PerfectGrade.initial (body e)),result := .asNg,
   classes := if sarva m then [.sarvadhatuka] else [],
   markers := if (EndingTone.raw .pl).pit then [.p] else [],pada := some .parasmai}

def suffix (m : Series) (e : Tail) : VerbAlternation.Suffix :=
  {cls := if sarva m then .sarva else .other, text := body e, tin := true,
   marks := if Retention.fromClass (transmitted m e) then [.ng] else [],
   tag := if e == .jus then .jus else .other}

def strong := "jAg".toList ++ B175.guna 'f'

def proposal (a : VerbAlternation.Suffix) : VerbAlternation.Site :=
  {left := "jAg".toList, trial := 'f', right := [], a, abhyasta := true,
   out := strong}

def raises (a : VerbAlternation.Suffix) :=
  VerbAlternation.regularRun (proposal a) || VerbAlternation.awakeRun (proposal a) ||
    VerbAlternation.jusRun (proposal a)

def Grant (a : VerbAlternation.Suffix) :=
  VerbAlternation.Regular (proposal a) ∨ VerbAlternation.Awake (proposal a) ∨
    VerbAlternation.JusGrade (proposal a)

theorem raises_iff (a : VerbAlternation.Suffix) : raises a = true ↔ Grant a := by
  rw [raises,Bool.or_eq_true,Bool.or_eq_true,VerbAlternation.exactRegular.iff_spec,
    VerbAlternation.exactAwake.iff_spec,VerbAlternation.exactJus.iff_spec,Grant,or_assoc]

theorem inherited (m : Series) (e : Tail) : (suffix m e).marks = [.ng] := by
  have h : Retention.fromClass (transmitted m e) = true := by
    rw [Retention.exactClass.iff_spec]
    refine ⟨?_,?_,rfl⟩
    · simp [transmitted,class_ok]
    · intro marker hk
      change marker ∈ ([] : List Sound) at hk
      contradiction
  simp [suffix,h]

-- connects: Panini.Certified.Retention | Panini.Certified.VerbAlternation | grade_iff | The affix has ordinary ṅit even under jus. Neither the regular nor the lexical grade overcomes it. Only the independent jus grant succeeds.
theorem grade_iff (m : Series) (e : Tail) :
    ¬ VerbAlternation.Regular (proposal (suffix m e)) ∧
    ¬ VerbAlternation.Awake (proposal (suffix m e)) ∧
    (raises (suffix m e) = true ↔ e = .jus) := by
  have n : VerbAlternation.Mark.ng ∈ (suffix m e).marks := by rw [inherited]; simp
  have r : ¬ VerbAlternation.Regular (proposal (suffix m e)) := fun h => h.1.2.2.2.1 n
  have a : ¬ VerbAlternation.Awake (proposal (suffix m e)) := fun h => h.2.2.2.2.1 n
  refine ⟨r,a,?_⟩
  rw [raises_iff,Grant,or_iff_right r,or_iff_right a]
  constructor
  · intro h
    have tag := h.1
    cases e <;> first | rfl | contradiction
  · rintro rfl
    refine ⟨rfl,?_,rfl,⟨['a','r'],?_,rfl⟩⟩
    change VerbAlternation.Mark.yasNg ∉ (suffix m .jus).marks
    rw [inherited]
    decide
    exact .inr (.inr (.inl ⟨.inl rfl,rfl⟩))

def base (g : Bool) : Text :=
  if g then strong else (EndingTone.key .wake).toList

def augment (m : Series) (b : Text) : StemChanges.Past :=
  ⟨if m == .imperfect then .lang else .other,.other,'j',b.tail,('a' :: b,some 0)⟩

def connected (m : Series) (e : Tail) (g : Bool) :=
  let b := base g
  let a := augment m b
  PerfectGrade.join (if StemChanges.addPast 'a' a then a.out.1 else b) (body e)

def plain (m : Series) (e : Tail) (g : Bool) :=
  (if m = .imperfect then ['a'] else []) ++
  (if g then "jAgar".toList else "jAgr".toList) ++
  (if e = .jus then "us".toList else "ati".toList)

-- connects: Panini.Certified.StemChanges | Panini.Whole.PerfectGrade | contact | Initial aṭ and the final glide are independent. Either possible onset triggers yaṇ exactly where ṛ has survived.
theorem contact (m : Series) (e : Tail) (g : Bool) :
    connected m e g = plain m e g := by
  have add : StemChanges.addPast 'a' (augment m (base g)) = true ↔ m = .imperfect := by
    rw [StemChanges.exactPast.iff_spec]
    cases m <;> cases g <;>
      simp [StemChanges.AddPast,StemChanges.PastDomain,augment] <;> rfl
  have glide : Sandhi.beforeVowel Sandhi.yan (PerfectGrade.edge (body e)) = true := by
    rw [Sandhi.exactGlide.iff_spec]
    refine ⟨rfl,Or.inl ?_,.«ṛ»,[Sandhi.basic .r],rfl,by decide,rfl⟩
    cases e <;> decide
  simp only [connected,add,PerfectGrade.join,glide,Bool.and_true]
  cases m <;> cases e <;> cases g <;> rfl

def realize (m : Series) : List ((Tail × Bool) × String) :=
  (resolve m).toList.flatMap fun e =>
    let g := raises (suffix m e)
    (Phonemes.slpToIAST? (String.mk (connected m e g))).toList.map fun w =>
      ((e,g),FinalLoss.pause w)

def Evidence (m : Series) (p : Tail × Bool) (w : String) : Prop :=
  Proper m p.1 ∧ (p.2 = true ↔ Grant (suffix m p.1)) ∧
  ∃ u, Phonemes.slpToIAST? (String.mk (plain m p.1 p.2)) = some u ∧ FinalLoss.Paused u w

-- connects: Panini.Certified.VerbAlternation | Panini.Whole.FinalLoss | realize_iff | After grade and junction the s of the marker-stripped jus exponent is the input to ru and visarga.
theorem realize_iff (m : Series) (p : Tail × Bool) (w : String) :
    (p,w) ∈ realize m ↔ Evidence m p w := by
  obtain ⟨e,g⟩ := p
  simp only [realize,List.mem_flatMap,Option.mem_toList,List.mem_map,Prod.mk.injEq,
    contact,Evidence,FinalLoss.pause_iff,← raises_iff]
  constructor
  · rintro ⟨t,h,u,k,⟨rfl,rfl⟩,rfl⟩
    exact ⟨(priority ..).1.mp h,Iff.rfl,u,k,rfl⟩
  · rintro ⟨h,b,u,k,rfl⟩
    have eq : g = raises (suffix m e) := by
      cases g <;> cases hh : raises (suffix m e) <;> simp [hh] at b ⊢
    subst g
    exact ⟨e,(priority ..).1.mpr h,u,k,⟨rfl,rfl⟩,rfl⟩

def predicted : Series → String
  | .present => "jāgrati"
  | .imperfect => "ajāgaruḥ"

def trace (m : Series) := (winner m, decide (m = .imperfect))

theorem evidence_iff (m : Series) (p : Tail × Bool) (w : String) :
    Evidence m p w ↔ p = trace m ∧ w = predicted m := by
  obtain ⟨e,g⟩ := p
  simp only [Evidence,(priority m e).2,← raises_iff,(grade_iff m e).2.2,
    FinalLoss.pause_iff,trace,Prod.mk.injEq,and_assoc]
  apply and_congr_right
  rintro rfl
  cases m <;> cases g <;> simp [winner] <;>
    first
    | change (∃ u, some "jāgrati" = some u ∧ w = FinalLoss.pause u) ↔ _
      simp only [Option.some.injEq,exists_eq_left']; rfl
    | change (∃ u, some "ajāgarus" = some u ∧ w = FinalLoss.pause u) ↔ _
      simp only [Option.some.injEq,exists_eq_left']; rfl

def forms : Pass Series (Tail × Bool) String where
  accepts _ := True
  allows := Evidence
  run := realize
  checked := realize_iff
  progress m := ⟨fun _ => ⟨trace m,predicted m,(evidence_iff ..).mpr ⟨rfl,rfl⟩⟩,
    fun _ => trivial⟩

def grammar := opening.chain forms (fun _ _ _ _ => trivial)

def Surface (x : Input) (w : String) :=
  Domain x ∧ ((x.event ∈ x.sma ∧ w = "jāgrati") ∨ (x.event ∉ x.sma ∧ w = "ajāgaruḥ"))

-- connects: Panini.Whole.VidWitness | Panini.Certified.VerbAlternation | surface_iff | The target of narrative sma determines whether ordinary ṅit actually prevents guṇa in this witnessed report.
theorem surface_iff (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Surface x w := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨_,m,p⟩,a,b⟩
    obtain ⟨h,t⟩ : Reading x m := a
    have eq := ((evidence_iff m p w).mp b).2
    refine ⟨h,?_⟩
    cases m
    · exact .inl ⟨t.mp rfl,eq⟩
    · exact .inr ⟨(fun e => by cases t.mpr e),eq⟩
  · rintro ⟨h,⟨s,rfl⟩ | ⟨s,rfl⟩⟩
    · exact ⟨((),.present,trace .present),⟨h,iff_of_true rfl s⟩,
        (evidence_iff ..).mpr ⟨rfl,rfl⟩⟩
    · exact ⟨((),.imperfect,trace .imperfect),⟨h,iff_of_false (by decide) s⟩,
        (evidence_iff ..).mpr ⟨rfl,rfl⟩⟩

theorem progress (x : Input) (h : Domain x) :
    (((),series x,trace (series x)),predicted (series x)) ∈ grammar.run x :=
  (grammar.checked ..).mpr
    ⟨(reading_iff ..).mp ⟨(ready_iff x).mpr h,rfl⟩,(evidence_iff ..).mpr ⟨rfl,rfl⟩⟩

/-- Recover the trigger, replacement and changed grade from every successful
trace, including when the scene also contains sma linked elsewhere. -/
theorem recover (x : Input) (m : Series) (e : Tail) (g : Bool) (w : String)
    (h : (((),m,e,g),w) ∈ grammar.run x) :
    (g = true ↔ x.event ∉ x.sma) ∧ (e = .jus ↔ g = true) ∧
    (w = "ajāgaruḥ" ↔ e = .jus) := by
  obtain ⟨a,b⟩ := (grammar.checked ..).mp h
  have link : m = .present ↔ x.event ∈ x.sma := a.2
  obtain ⟨p,rfl⟩ := (evidence_iff m (e,g) w).mp b
  simp only [trace,Prod.mk.injEq] at p
  rw [p.1,p.2,← link]
  cases m <;> decide

/-- Two acyclic stages. Every list inspected in the first one is finite.
The second stage has one candidate ending and one possible transcription. -/
theorem bounded (x : Input) : (grammar.run x).length ≤ 1 := by
  have b (m : Series) : (realize m).length ≤ 1 := by
    unfold realize
    cases resolve m with
    | none => exact Nat.zero_le _
    | some e =>
      cases h : Phonemes.slpToIAST? (String.mk (connected m e (raises (suffix m e)))) <;>
        simp [h]
  change ((opening.run x).flatMap _).length ≤ 1
  simp only [opening]
  split
  · simpa [forms] using b (series x)
  · exact Nat.zero_le _

-- connects: Panini.Derivation.LingEndings | Panini.Whole.EndingTone | switch | Before linking sma the earlier laṅ calculation is recovered for either school. Linking it recovers the spelling assumed in the present accent study.
theorem switch (x : Input) (h : Domain x) (n : x.event ∉ x.sma)
    (t : B063.Tradition) (w : String) :
    (w ∈ grammar.outputs x ↔ w ∈ Derivation.LingEndings.past t .jagr) ∧
    (w ∈ grammar.outputs (VidWitness.attach x) ↔
      w = EndingTone.spelling {root := .wake,number := .pl}) := by
  have d : Domain (VidWitness.attach x) := h
  have a : (VidWitness.attach x).event ∈ (VidWitness.attach x).sma := List.mem_cons_self
  have prev : Derivation.LingEndings.past t .jagr = ["ajāgaruḥ"] := by cases t <;> rfl
  have current : EndingTone.spelling {root := .wake,number := .pl} = "jāgrati" := rfl
  simp only [surface_iff,Surface,h,n,d,a,prev,current,List.mem_singleton]
  simp

def report : Input :=
  {event := 17,actor := ⟨3,5⟩,time := ⟨40,30,20,⟨22,some 2⟩,[]⟩,
   seen := [17],sma := [18]}

theorem examples :
    grammar.outputs report = ["ajāgaruḥ"] ∧
    grammar.outputs (VidWitness.attach report) = ["jāgrati"] := ⟨rfl,rfl⟩

theorem controls :
    grammar.outputs {report with actor := ⟨3,2⟩} = [] ∧
    grammar.outputs {report with seen := [18]} = [] ∧
    grammar.outputs {report with time := {report.time with more := [⟨35,some 2⟩]}} = [] ∧
    "ajāgruḥ" ∉ grammar.outputs report ∧
    "jāgarati" ∉ grammar.outputs (VidWitness.attach report) := by
  rw [examples.1,examples.2]
  exact ⟨rfl,rfl,rfl,by decide,by decide⟩

end Panini.Whole.AwakeGrade
