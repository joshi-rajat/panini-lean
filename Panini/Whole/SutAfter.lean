import Panini.Whole.SutContact
import Panini.Whole.RuFinish
import Panini.Certified.SibilantCases

/-!
# Following the independent suṭ of SutContact

Read two cuts in the *returned* form. The preverb edge determines
whether m meets the inserted s itself. At the other cut, the actual
suṭ can be adjacent to the preverb, separated by aṭ, or behind a
copy. Placement can reach past a copy even where ṣatva cannot.
Among the three preverbs of 8.3.70–71, the six insertion clauses
allow only pari. The role of the intervening material matters even
when the phone strings at the two cuts agree.

Use the analysis of Hiatus.Sut with one governing preverb and a
single root occurrence. Preverb sandhi is already supplied, e.g.
pary before aṭ as in Batch.B194.pariSah. Require sam at the stage
with its ordinary oral a and visible final m. On that arm use the
pada edge and ru reading of Certified.SibilantLimits. In direct
contact 8.3.5 preempts ordinary 8.3.23. Keep both the nasal vowel
(combining tilde) and the separate anusvāra, then show the visarga
licensed by the very s that was inserted. Stop there on the ru arm.
The two ḥ strings are intermediate. The treatment of ḥ before sk,
the competing direct-s account and the final spelling of saṃskartā
are outside this pass. With intervening material test the actual
next phone for 8.3.23, before any later place assimilation.

For other preverbs preserve the supplied left edge. An unchanged s
records absence of change by these two ṣatva rules or the option
of 71. No claim about other treatments, tense, production of the
root tail, or unanalysed spellings.

* Kāśikā 6.1.137 and 8.3.70, including pariṣkaroti, paryaṣkarot,
  paryaskarot. See also 8.3.71 on the extension across aṭ.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.137.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.70.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.71.htm
* Nyāsa 8.3.5 discusses 8.3.23, ru, nasalization and visarga.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.5.htm
* Laghu-Siddhānta-Kaumudī on 6.1.141 for pratiskirati.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.141.htm
-/

namespace Panini.Whole.SutAfter

open Batch Certified
open B126 (Form Phone)
open Hiatus (Intervening)
open SutContact (Frame Cause Meaning verbFor Valid)

structure Cut where
  pre : Form
  between : Form
  focus : Option Phone
  rest : Form

def read (f : Frame) (i : Nat) (w : Form) : Cut :=
  let left := w.take i
  let right := w.drop i
  ⟨left.take f.pre.length,left.drop f.pre.length,right.head?,right.tail⟩

def gap (f : Frame) := f.gap.flatMap Intervening.sounds

def splitForm (f : Frame) : Cut := ⟨f.pre,gap f,some (.p .s),f.root⟩

theorem read_eq {f : Frame} {r : Cause} {i : Nat} {w : Form} (h : Valid f r i w) :
    read f i w = splitForm f := by
  obtain ⟨rfl,rfl⟩ := SutContact.forced h
  simp only [read,SutContact.insert,List.take_left,List.drop_left]
  simp [SutContact.Frame.left,splitForm,gap]

/-- No insertion index or target string in the input criterion. -/
def Source (f : Frame) (r : Cause) :=
  Meaning f r ∧ f.verb = verbFor r ∧ f.connected = true ∧
    (∀ g ∈ f.gap, g = .augA ∨ ∃ xs, g = .redup xs) ∧
    ∃ tail, f.root = Phone.p .k :: tail

theorem source_iff (f : Frame) (r : Cause) :
    (∃ i w, Valid f r i w) ↔ Source f r := by
  constructor
  · rintro ⟨_,_,m,v,c,g,t,e,_⟩
    exact ⟨m,v,c,fun a ha => (g (List.ne_nil_of_mem ha)).2 a ha,t,e⟩
  · rintro ⟨m,v,c,g,t,e⟩
    exact ⟨_,_,m,v,c,fun _ => ⟨SutContact.has_key f r m,g⟩,t,e,rfl,rfl⟩

/-! ## The inserted segment, distinct from any copy -/

def classify : Intervening → Retroflexion.Gap
  | .augA => .augmentA
  | .redup _ => .copy
  | .other _ => .intervening

theorem one_a (xs : List Intervening) :
    xs.map classify = [.augmentA] ↔ xs = [.augA] := by
  cases xs with
  | nil => simp
  | cons a xs => cases a <;> simp [classify]

def prep (k : Option String) : Retroflexion.Preverb :=
  if k = some "pari" then .pari else if k = some "ni" then .ni else
  if k = some "vi" then .vi else if k = some "prati" then .prati else .other

def sib (b : Bool) : Sound := if b then .«ṣ» else .s

def query (f : Frame) (c : Cut) (b : Bool) : SibilantCases.Verbal :=
  let pre := c.pre.map Retroflexion.Letter.simple
  let before := pre ++ c.between.map Retroflexion.Letter.simple
  let after := c.rest.map Retroflexion.Letter.simple
  {prep := prep f.key, edge := pre, upasarga := f.key.isSome,
   item := .sut, gap := f.gap.map classify,
   site := {before,after,focus := (c.focus.map Retroflexion.Letter.simple).getD .other,
            inSamhita := f.connected, padaFinal := c.rest.isEmpty,
            out := before ++ Retroflexion.lit (sib b) :: after}}

theorem only_pari {f : Frame} {r : Cause} (h : Source f r) (c : Cut) (b : Bool) :
    SibilantCases.Three (query f c b) ↔ f.key = some "pari" := by
  have member : f.key = some "sam" ∨ f.key = some "pari" ∨ f.key = some "upa" ∨
      f.key = some "prati" ∨ f.key = some "apa" := by
    have m := h.1
    cases r <;> simp only [Meaning] at m
    · exact m.1.imp_right fun a => a.imp_right Or.inl
    · exact m.1.imp_right fun a => a.imp_right Or.inl
    · exact .inr (.inr (.inl m.1))
    · exact .inr (.inr (.inl m.1))
    · exact .inr (.inr (m.1.imp_right Or.inl))
    · exact .inr (.inr (.inr (.inr m.1)))
  rcases member with k|k|k|k|k <;>
    simp [SibilantCases.Three,query,k,prep]

def license (f : Frame) (c : Cut) (b : Bool) :=
  let q := query f c b
  SibilantCases.onThree q || SibilantCases.optionalA q

theorem license_iff {f : Frame} {r : Cause} (h : Source f r) (b : Bool) :
    license f (splitForm f) b = true ↔
      f.key = some "pari" ∧ ((f.gap = [] ∧ b = true) ∨ f.gap = [.augA]) := by
  have key : f.key.isSome = true := Option.isSome_iff_exists.mpr (SutContact.has_key f r h.1)
  obtain ⟨t,eq⟩ := h.2.2.2.2
  simp only [license,Bool.or_eq_true,SibilantCases.exactThree.iff_spec,
    SibilantCases.exactFive.iff_spec,SibilantCases.OnThreeSpec,
    SibilantCases.OptionalASpec,only_pari h]
  simp only [query,one_a]
  cases b <;> simp [query,splitForm,Retroflexion.Input,Retroflexion.Result,
    Retroflexion.Both,SibilantCases.Linked,SibilantCases.LastFive,key,h.2.2.1,
    eq,sib,Retroflexion.lit,one_a,and_or_left]

def choices (f : Frame) (c : Cut) :=
  [false,true].filter fun b => license f c b || (!b && !license f c true)

def Onset (f : Frame) (b : Bool) :=
  (b = true ∧ f.key = some "pari" ∧ (f.gap = [] ∨ f.gap = [.augA])) ∨
  (b = false ∧ (f.key ≠ some "pari" ∨ f.gap ≠ []))

theorem choices_iff {f : Frame} {r : Cause} (h : Source f r) (b : Bool) :
    b ∈ choices f (splitForm f) ↔ Onset f b := by
  have no : (!license f (splitForm f) true) = true ↔
      ¬ (f.key = some "pari" ∧ (f.gap = [] ∨ f.gap = [.augA])) := by
    rw [Bool.not_eq_true',← Bool.not_eq_true,license_iff h]
    simp
  cases b <;> by_cases p : f.key = some "pari" <;>
    by_cases d : f.gap = [] <;> simp [choices,Onset,no,license_iff h,p,d]
  exact Classical.em _

/-! ## The edge of sam

The lookahead for final m starts at the preverb edge. Its lexical
identity comes from the ordered pieces, not from finding an s.
The augment itself has its own position even when a phonologically
empty piece lies in the way. -/

def sam : Form := [.p .s,.p .a,.p .m]

def next (c : Cut) := (c.between ++ c.focus.toList).head?

def visible (p : Option Phone) := (p.map Sibilants.Letter.plain).getD .other

def edge (f : Frame) (c : Cut) : SibilantLimits.Border :=
  {key := f.key.getD "", connected := f.connected,
   last := (c.pre.getLast?.map Phone.radical).getD .h,
   previous := visible c.pre.dropLast.getLast?,
   next := visible (next c), nextKey := if f.gap.isEmpty then "suṭ" else ""}

def ordinary (f : Frame) (c : Cut) :=
  Sibilants.finalM
    {Sibilants.propose (visible c.pre.getLast?) (visible (next c)) .anusvara
     with connected := f.connected}

def BeforeHal (f : Frame) :=
  Sibilants.Hal (visible (gap f ++ [Phone.p .s]).head?)

theorem ordinary_iff {f : Frame} {r : Cause} (h : Source f r) (p : f.pre = sam) :
    ordinary f (splitForm f) = true ↔ BeforeHal f := by
  simp [ordinary,Sibilants.exactFinalM.iff_spec,Sibilants.FinalMSpec,Sibilants.propose,
    Sibilants.Output,splitForm,next,h.2.2.1,p,sam,BeforeHal,visible,Sibilants.lit]

theorem ru_iff {f : Frame} {r : Cause} (h : Source f r)
    (k : f.key = some "sam") (p : f.pre = sam) :
    SibilantLimits.sam (edge f (splitForm f)) = true ↔ f.gap = [] := by
  rw [SibilantLimits.exactSam.iff_spec]
  by_cases d : f.gap = [] <;>
    simp [SibilantLimits.SamSpec,SibilantLimits.AtEdge,edge,next,visible,splitForm,
      h.2.2.1,k,p,sam,d,gap,Sibilants.lit,Phone.radical]

def nasal (q : SibilantLimits.Border) (b : Bool) :=
  let n : SibilantLimits.Nasal := {border := q,out := (q.previous,b)}
  if b then SibilantLimits.nasalChoice n
  else SibilantLimits.insertSign ⟨n,[q.previous,.anusvara]⟩

theorem nasal_options (q : SibilantLimits.Border) (s : SibilantLimits.sam q = true)
    (b : Bool) : nasal q b = true := by
  have a := (SibilantLimits.exactSam.iff_spec _).mp s
  have src : SibilantLimits.SourceSpec q := ⟨a.2.2.2.2,.inl a⟩
  have free : ¬ SibilantLimits.ForceSpec q := by
    intro h
    have atClass := h.2
    rw [a.2.2.2.1,← SibilantLimits.at_iff] at atClass
    exact (by decide : SibilantLimits.aT (Sibilants.lit .s) ≠ true) atClass
  cases b <;>
    simp [nasal,SibilantLimits.exactNasalChoice.iff_spec,SibilantLimits.exactSign.iff_spec,
      SibilantLimits.NasalChoiceSpec,SibilantLimits.InsertSignSpec,src,free]

def body (c : Cut) (b : Bool) :=
  (Ru.spell c.pre.dropLast).toList ++ [if b then '̃' else 'ṃ']

def breath (f : Frame) (c : Cut) (b : Bool) : Pause.VisargaQuery :=
  let stop := if (edge f c).out == .ru then B191.Phone.ru else .nasal .labial
  ⟨body c b,stop,Ru.atSite (next c),body c b ++ ['ḥ']⟩

def nasalForms (f : Frame) (c : Cut) :=
  ([true,false].filter fun b =>
    nasal (edge f c) b && Pause.visargaRun (breath f c b)).map fun b =>
      String.mk (breath f c b).result

theorem before_s {f : Frame} (d : f.gap = []) (b : Bool) :
    Pause.visargaRun (breath f (splitForm f) b) = true := by
  apply (Pause.exactVisarga.iff_spec _).mpr
  refine ⟨.inr rfl,.inr (.inl ⟨.s,?_,.inr (.inr (.inr rfl))⟩),rfl⟩
  simp [breath,next,splitForm,gap,d]
  rfl

theorem nasal_forms {f : Frame} {r : Cause} (h : Source f r)
    (k : f.key = some "sam") (p : f.pre = sam) (d : f.gap = []) :
    nasalForms f (splitForm f) = ["sãḥ","saṃḥ"] := by
  have m := (ru_iff h k p).mpr d
  simp only [nasalForms,List.filter_cons,nasal_options _ m,before_s d,
    Bool.true_and,if_true,List.map_cons]
  simp only [breath,body,splitForm,p]
  rfl

def preceding (f : Frame) (c : Cut) : List String :=
  if f.key = some "sam" then
    if c.pre != sam then []
    else if SibilantLimits.sam (edge f c) then nasalForms f c
    else if ordinary f c then [Ru.spell c.pre.dropLast ++ "ṃ"] else [Ru.spell c.pre]
  else [Ru.spell c.pre]

def Prefix (f : Frame) (s : String) :=
  (f.key ≠ some "sam" ∧ s = Ru.spell f.pre) ∨
  (f.key = some "sam" ∧ f.pre = sam ∧
    ((f.gap = [] ∧ (s = "sãḥ" ∨ s = "saṃḥ")) ∨
     (f.gap ≠ [] ∧ ((BeforeHal f ∧ s = "saṃ") ∨ (¬ BeforeHal f ∧ s = "sam")))))

theorem preceding_iff {f : Frame} {r : Cause} (h : Source f r) (s : String) :
    s ∈ preceding f (splitForm f) ↔ Prefix f s := by
  by_cases k : f.key = some "sam"
  · by_cases p : f.pre = sam
    · have same : (splitForm f).pre = sam := p
      simp only [preceding,k,if_true,same,bne_self_eq_false,Bool.false_eq_true,if_false,
        ru_iff h k p,ordinary_iff h p]
      by_cases d : f.gap = []
      · simp [Prefix,k,p,d,nasal_forms h k p d]
      · by_cases m : BeforeHal f <;>
          simp [Prefix,k,p,d,m,ordinary_iff h p,show Ru.spell sam = "sam" from rfl,
            show Ru.spell sam.dropLast ++ "ṃ" = "saṃ" from rfl]
    · simp [preceding,k,splitForm,p,Prefix]
  · simp [preceding,k,splitForm,Prefix]

/-! ## Continuation and inversion

The two edits never co-occur. Both require the same earlier
verb, and each excludes the competing preverb. -/

theorem origin {f : Frame} {r : Cause} (h : Source f r)
    (k : f.key = some "sam" ∨ f.key = some "pari") :
    f.verb = .karoti ∧ (r = .ornament ∨ r = .gather) := by
  obtain ⟨m,v,_⟩ := h
  rcases k with k|k <;> cases r <;> simp_all [Meaning,verbFor]

theorem priority {f : Frame} {r : Cause} {i : Nat} {w : Form}
    (h : Valid f r i w) (k : f.key = some "sam") (p : f.pre = sam) (d : f.gap = []) :
    ordinary f (read f i w) = true ∧
    SibilantLimits.sam (edge f (read f i w)) = true ∧
    preceding f (read f i w) = ["sãḥ","saṃḥ"] ∧
    true ∉ choices f (read f i w) := by
  have src := (source_iff f r).mp ⟨_,_,h⟩
  have ru := (ru_iff src k p).mpr d
  rw [read_eq h]
  refine ⟨(ordinary_iff src p).mpr ?_,ru,?_,?_⟩
  · simp only [BeforeHal,gap,d]
    rw [← Sibilants.hal_iff]
    decide
  · have same : (splitForm f).pre = sam := p
    simp [preceding,k,same,ru,nasal_forms src k p d]
  · simp [choices_iff src,Onset,k]

def emit (c : Cut) (s : String) (b : Bool) :=
  s ++ Ru.spell c.between ++ Ru.spell (Phone.p (sib b) :: c.rest)

def continueAt (f : Frame) (i : Nat) (w : Form) :=
  let c := read f i w
  (preceding f c).flatMap fun s => (choices f c).map (emit c s)

def Spelling (f : Frame) (z : String) :=
  ∃ s b, Prefix f s ∧ Onset f b ∧
    z = s ++ Ru.spell (gap f) ++ ((if b then "ṣ" else "s") ++ Ru.spell f.root)

theorem emitted (f : Frame) (s : String) (b : Bool) :
    emit (splitForm f) s b =
    s ++ Ru.spell (gap f) ++ ((if b then "ṣ" else "s") ++ Ru.spell f.root) := by
  have e : Ru.spell (Phone.p (sib b) :: f.root) =
      Ru.spell [Phone.p (sib b)] ++ Ru.spell f.root :=
    Grammar.Phonemes.spell_append [Grammar.Phonemes.from126 (.p (sib b))] _
  simp only [emit,splitForm,e]
  cases b <;> rfl

theorem continuation {f : Frame} {r : Cause} {i : Nat} {w : Form}
    (h : Valid f r i w) (z : String) :
    z ∈ continueAt f i w ↔ Spelling f z := by
  have src := (source_iff f r).mp ⟨_,_,h⟩
  simp only [continueAt,read_eq h,List.mem_flatMap,List.mem_map,
    preceding_iff src,choices_iff src,emitted,Spelling]
  constructor
  · rintro ⟨s,ps,b,hb,e⟩
    exact ⟨s,b,ps,hb,e.symm⟩
  · rintro ⟨s,b,ps,hb,e⟩
    exact ⟨s,ps,b,hb,e.symm⟩

def run (f : Frame) : List (Cause × String) :=
  (SutContact.run f).flatMap fun (r,i,w) => (continueAt f i w).map (r,·)

-- connects: Panini.Whole.SutContact | Panini.Certified.SibilantCases | run_iff | The placement history recovered from the inserted word distinguishes mandatory direct ṣ from the aṭ alternative and the unextended copy path.
-- connects: Panini.Whole.SutContact | Panini.Certified.SibilantLimits | run_iff | The very suṭ inserted before k can meet sam directly, producing both licensed nasal treatments only at the preverb edge.
-- connects: Panini.Certified.Pause | Panini.Certified.Sibilants | run_iff | Visarga from the winning ru route and ordinary final-m substitution apply at different contacts with the same preverb.
theorem run_iff (f : Frame) (r : Cause) (z : String) :
    (r,z) ∈ run f ↔ Source f r ∧ Spelling f z := by
  simp only [run,List.mem_flatMap,Prod.exists,SutContact.sound_complete,List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_,i,w,h,_,v,rfl,rfl⟩
    exact ⟨(source_iff ..).mp ⟨_,_,h⟩,(continuation h _).mp v⟩
  · rintro ⟨src,form⟩
    obtain ⟨i,w,h⟩ := (source_iff ..).mpr src
    exact ⟨r,i,w,h,z,(continuation h _).mpr form,rfl,rfl⟩

/-- No choice of interpretation of karoti or kirati is lost. The
one additional input check concerns the visible form of sam. -/
theorem progress (f : Frame) (r : Cause) :
    (∃ z, (r,z) ∈ run f) ↔
      r ∈ SutContact.causes f ∧ (f.key = some "sam" → f.pre = sam) := by
  simp only [run_iff,SutContact.causes_iff,source_iff]
  constructor
  · rintro ⟨_,src,s,b,ps,_⟩
    refine ⟨src,fun k => ?_⟩
    exact (ps.resolve_left (fun c => c.1 k)).2.1
  · rintro ⟨src,ok⟩
    have p : ∃ s, Prefix f s := by
      by_cases k : f.key = some "sam"
      · by_cases d : f.gap = []
        · exact ⟨_,.inr ⟨k,ok k,.inl ⟨d,.inl rfl⟩⟩⟩
        · by_cases a : BeforeHal f
          · exact ⟨_,.inr ⟨k,ok k,.inr ⟨d,.inl ⟨a,rfl⟩⟩⟩⟩
          · exact ⟨_,.inr ⟨k,ok k,.inr ⟨d,.inr ⟨a,rfl⟩⟩⟩⟩
      · exact ⟨_,.inl ⟨k,rfl⟩⟩
    have t : ∃ b, Onset f b := by
      by_cases k : f.key = some "pari"
      · by_cases d : f.gap = []
        · exact ⟨true,.inl ⟨rfl,k,.inl d⟩⟩
        · exact ⟨false,.inr ⟨rfl,.inr d⟩⟩
      · exact ⟨false,.inr ⟨rfl,.inl k⟩⟩
    obtain ⟨s,ps⟩ := p
    obtain ⟨b,hb⟩ := t
    exact ⟨_,src,s,b,ps,hb,rfl⟩

/-! ## Attested pari spellings and boundary controls -/

def present : Frame :=
  {SutContact.sample [] with
   key := some "pari",pre := [.p .p,.p .a,.p .r,.p .i],
   senses := [.ornament]}

def past : Frame :=
  {present with
   pre := [.p .p,.p .a,.p .r,.p .y],gap := [.augA],
   root := [.p .k,.p .a,.p .r,.p .o,.p .t]}

def scatter : Frame :=
  {key := some "prati",pre := [.p .p,.p .r,.p .a,.p .t,.p .i],verb := .kirati,
   root := [.p .k,.p .i,.p .r,.p .a,.p .t,.p .i],senses := [.harm]}

theorem pari_examples :
    run present = [(.ornament,"pariṣkaroti")] ∧
    run past = [(.ornament,"paryaskarot"),(.ornament,"paryaṣkarot")] ∧
    run scatter = [(.harm,"pratiskirati")] ∧
    run {scatter with key := some "vi"} = [] ∧
    run {past with connected := false} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Synthetic contrast with *identical* post-placement phones.
A reduplicant remains transparent to 6.1.136. It cannot take the
aṭ privilege of 8.3.71. An opaque piece fails already at insertion. -/
theorem equal_material :
    let copied := {past with gap := [.redup [.p .a]]}
    let opaqueGap := {past with gap := [.other [.p .a]]}
    SutContact.run copied = SutContact.run past ∧
    run copied = [(.ornament,"paryaskarot")] ∧
    SutContact.insert opaqueGap = SutContact.insert past ∧ run opaqueGap = [] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def maker : Frame :=
  {present with
   key := some "sam",pre := sam,
   root := [.p .k,.p .a,.p .r,.p .t,.aa]}

/-- The first two outputs show only the stage preceding the final
treatment of visarga. With aṭ, m faces a vowel. With a consonantal
copy, m faces the copy itself and the ordinary anusvāra is visible. -/
theorem sam_examples :
    run maker = [(.ornament,"sãḥskartā"),(.ornament,"saṃḥskartā")] ∧
    run {past with key := some "sam",pre := sam} = [(.ornament,"samaskarot")] ∧
    run {maker with gap := [.redup [.p .c,.p .a]],root := [.p .k,.aa,.p .r,.p .a]} =
      [(.ornament,"saṃcaskāra")] ∧
    run {maker with pre := [.p .s,.p .a]} = [] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem several_grounds :
    run {past with senses := [.ornament,.aggregate]} =
      [(.ornament,"paryaskarot"),(.ornament,"paryaṣkarot"),
       (.gather,"paryaskarot"),(.gather,"paryaṣkarot")] ∧
    run (SutContact.sample []) =
      [(.ornament,"upaskaroti"),(.gather,"upaskaroti"),(.effort,"upaskaroti")] := by
  exact ⟨rfl,rfl⟩

end Panini.Whole.SutAfter
