import Panini.Certified.MeasuresOfTime
import Panini.Certified.NominalBases
import Panini.Certified.LexicalChanges
import Panini.Certified.WordEndings
import Panini.Certified.Pause

/-!
# Possessive stems in the masculine nominative singular

Derive positive support from observations on a particular bearer. The
input gives the interpreted possession or location, the two supporting
cases and the lexical analysis including the intended sense. Use
join-ready IAST constituents. The listed lexical grants use simple
bases. The short-a tests on a living bearer and a time ordinal see
the full structure. For the two named simplex diseases 5.2.129
modifies the ini already granted by 128, leaving no unaugmented ini.

We select just the contributions of 5.2.120, 123–126, 128–130 and
138–140 on the derivative branch. The speech analysis includes
both quantity and evaluation. These are separate from the overall
aspect of possession. In the register question at 123 we follow
Certified.MeasuresOfTime.exactWool and use B108 for realization only.
This fragment omits the 127 open group, default matup, ViniName's
other licenses and any additional competition between families.

Take a single masculine bearer in non-vocative use with regular su
already reduced to s. The final window either ends in a short vowel
or contains in. In the latter the penult lengthens and su disappears.
This makes n final in the pada. On the other branch the s of su
remains for ru and visarga. Earlier segments outside the inspected
window are carried through unchanged. Assume no other phonological
edits, special deletion prohibitions, accent or following word.

The lexical readings are those in Certified.MeasuresOfTime, with
the boundary forms in Batch.B108, especially speech_override,
ordinal_examples and seven_realizations. See the Kāśikā on 5.2
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
and on 6.4.13, 6.1.68, 8.2.7, 8.2.66 and 8.3.15 as cited in
Certified.NominalBases, LexicalChanges, WordEndings and Pause.
-/

namespace Panini.Whole.PropertyHolder
open Batch Certified MeasuresOfTime
open B108 (Base Reading Sense Locus Route)
open Possession (Support Appropriate offer)

structure Input where
  base : Base
  bearer : Nat
  observations : List (Nat × Base)
  source : B106.Vibhakti := .nom
  target : B106.Vibhakti := .gen
  aspect : Possession.Aspect := .constant
  sense : Sense := .neutral
  analysis : Analysis := .other
  reading : Reading := .ordinary
  locus : Locus := .elsewhere
  temporal : Bool := false

def support (x : Input) : Support :=
  let occurrences := x.observations.filter (· == (x.bearer,x.base))
  ⟨x.source,x.target,occurrences.length,x.aspect⟩

def Related (x : Input) :=
  x.source = .nom ∧ (x.target = .gen ∨ x.target = .loc) ∧
  (x.bearer,x.base) ∈ x.observations ∧ x.aspect ≠ .incidental

theorem support_iff (x : Input) : Appropriate (support x) ↔ Related x := by
  have pos (ps : List (Nat × Base)) :
      (∃ n, ps.length = n+1) ↔ ∃ p, p ∈ ps := by
    cases ps with
    | nil => simp
    | cons p ps => exact iff_of_true ⟨ps.length,rfl⟩ ⟨p,by simp⟩
  cases a : x.aspect <;>
    simp [Appropriate,support,Related,pos,a]

abbrev Stem := Route × String

def candidates {α β : Type} (x : Input) (f : α → List β) (b : α) :=
  Possession.gate (Possession.supported (support x)) (f b)

theorem candidate_iff {α β : Type} [DecidableEq β] (x : Input)
    (f : α → List β) (b : α) (z : β) :
    z ∈ candidates x f b ↔ offer f ⟨support x,b,z⟩ = true := by
  rw [offer,List.contains_iff_mem]
  rfl

/-! Pair affix identities with the actual words. A speech term
keeps gmini except when both conditions of 125 hold. -/

def voicesFor (x : Input) (w : String) : List Stem :=
  match x.sense with
  | .speech much bad =>
    let s : Speech := ⟨w,much,bad⟩
    (candidates x ordinarySpeech s).map (made w) ++ candidates x excessiveSpeech s
  | _ => []

def Voice (x : Input) (w : String) (p : Stem) :=
  w = "vāc" ∧ ∃ much bad, x.sense = .speech much bad ∧
    ((¬(much = true ∧ bad = true) ∧ p = (.gmini,"vāgmin")) ∨
     (much = true ∧ bad = true ∧ (p = (.alac,"vācāla") ∨ p = (.atac,"vācāṭa"))))

theorem voice_iff (x : Input) (w : String) (p : Stem) :
    p ∈ voicesFor x w ↔ Related x ∧ Voice x w p := by
  cases h : x.sense with
  | speech m b =>
    simp only [voicesFor,h,List.mem_append,List.mem_map,candidate_iff,
      exactSpeaker.iff_spec,exactLoquacity.iff_spec,Possession.scope,support_iff]
    by_cases hw : w = "vāc"
    · subst w
      have form : made "vāc" .gmini = (.gmini,"vāgmin") := rfl
      by_cases a : Related x <;> cases m <;> cases b <;> simp [Voice,h,a,form,eq_comm]
    · simp [Voice,hw]
  | _ => simp [Voice,voicesFor,h]

/-- These forms expose the three distinct resolutions of final m
with a labial, a dental or y. -/
def Seven (u : String) (p : Stem) :=
  p = (.ba,u ++ "mba") ∨ p = (.bha,u ++ "mbha") ∨ p = (.yus,u ++ "ṃyu") ∨
  p = (.ti,u ++ "nti") ∨ p = (.tu,u ++ "ntu") ∨ p = (.ta,u ++ "nta") ∨
  p = (.yas,u ++ "ṃya")

def WaterOrJoy (x : Input) (w : String) (p : Stem) :=
  (w = "kam" ∧ x.analysis = .water ∧ Seven "ka" p) ∨
  (w = "śam" ∧ x.analysis = .happiness ∧ Seven "śa" p)

theorem seven_iff (x : Input) (w : String) (p : Stem) :
    p ∈ (candidates x sevenWays (w,x.analysis)).map (made w) ↔
      Related x ∧ WaterOrJoy x w p := by
  simp only [List.mem_map,candidate_iff,exactSeven.iff_spec,Possession.scope,
    support_iff,WaterOrJoy,Seven]
  constructor
  · rintro ⟨a,⟨h,e,o⟩,rfl⟩
    refine ⟨h,?_⟩
    rcases e with ⟨rfl,k⟩|⟨rfl,k⟩
    · refine .inl ⟨rfl,k,?_⟩
      rcases o with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · refine .inr ⟨rfl,k,?_⟩
      rcases o with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · rintro ⟨h,(⟨rfl,k,e⟩|⟨rfl,k,e⟩)⟩
    · refine ⟨p.1,⟨h,.inl ⟨rfl,k⟩,?_⟩,?_⟩ <;>
        rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · refine ⟨p.1,⟨h,.inr ⟨rfl,k⟩,?_⟩,?_⟩ <;>
        rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def named (x : Input) (w : String) :=
  candidates x shape (w,x.sense) ++ candidates x wool w ++ voicesFor x w ++
  candidates x lord (w,x.sense) ++
  (candidates x sevenWays (w,x.analysis)).map (made w) ++
  candidates x onlyBha w ++ candidates x markedYu (w,x.analysis)

def Lexical (x : Input) (w : String) (p : Stem) :=
  (w = "rūpa" ∧ (x.sense = .struck ∨ x.sense = .praised) ∧ p = (.yap,"rūpya")) ∨
  (w = "ūrṇā" ∧ p = (.yus,"ūrṇāyu")) ∨ Voice x w p ∨
  (w = "sva" ∧ x.sense = .authority ∧ p = (.amin,"svāmin")) ∨
  WaterOrJoy x w p ∨
  (w = "tundi" ∧ p = (.bha,"tundibha")) ∨ (w = "vali" ∧ p = (.bha,"valibha")) ∨
  (w = "vaṭi" ∧ p = (.bha,"vaṭibha")) ∨
  (w = "aham" ∧ x.analysis = .ego ∧ p = (.yus,"ahaṃyu")) ∨
  (w = "śubham" ∧ x.analysis = .auspiciousIndeclinable ∧ p = (.yus,"śubhaṃyu"))

theorem named_iff (x : Input) (w : String) (p : Stem) :
    p ∈ named x w ↔ Related x ∧ Lexical x w p := by
  simp only [named,List.mem_append,seven_iff,voice_iff,candidate_iff,
    exactDesign.iff_spec,exactWool.iff_spec,exactDominion.iff_spec,
    exactBha.iff_spec,exactEgo.iff_spec,Possession.scope,support_iff]
  by_cases h : Related x <;> simp [Lexical,h,or_assoc]


/-! Support for ini is established before testing whether its host
must take kuk. The latter test is on a lexical simplex. A matching
suffix of an arbitrary compound would give a false positive. -/

def eligible (x : Input) :=
  offer livingIni ⟨support x,⟨x.base,x.reading,x.locus⟩,.ini⟩ ||
  offer stages ⟨support x,⟨x.base,x.temporal,x.reading⟩,.ini⟩

def Ini (x : Input) :=
  (x.locus = .onLiving ∧ List.IsSuffix ['a'] x.base.stem.toList ∧
    ((∃ l r, x.base = .dvandva l r) ∨ x.reading = .disease ∨ x.reading = .reproach)) ∨
  ((∃ w, x.base = .ordinal w ∧ List.IsSuffix ['a'] w.toList) ∧
    x.temporal = true ∧ x.reading = .age)

theorem eligible_iff (x : Input) : eligible x = true ↔ Related x ∧ Ini x := by
  simp only [eligible,Bool.or_eq_true,exactLiving.iff_spec,exactAge.iff_spec,
    Possession.scope,OnAnimal,support_iff,Ini,and_true,and_or_left]

def adjustments (x : Input) :=
  match x.base with
  | .simple w => candidates x augmented ⟨w,x.reading,x.locus⟩
  | _ => []

def Augment (x : Input) (p : Stem) :=
  x.locus = .onLiving ∧ x.reading = .disease ∧
    ((x.base = .simple "vāta" ∧ p = (.kukIni,"vātakin")) ∨
     (x.base = .simple "atisāra" ∧ p = (.kukIni,"atisārakin")))

theorem adjustments_iff (x : Input) (p : Stem) :
    p ∈ adjustments x ↔ Related x ∧ Augment x p := by
  cases h : x.base <;> simp only [adjustments,h,candidate_iff,exactIllness.iff_spec,
    Possession.scope,Symptoms,Augment,support_iff] <;> simp

theorem prior_ini (x : Input) (p : Stem) (h : p ∈ adjustments x) : eligible x = true := by
  obtain ⟨r,l,d,(⟨a,_⟩|⟨a,_⟩)⟩ := (adjustments_iff ..).mp h
  all_goals
    refine (eligible_iff x).mpr ⟨r,.inl ⟨l,?_,.inr (.inl d)⟩⟩
    rw [a]
    decide

def plain (x : Input) : Stem := (.ini,x.base.stem.dropRight 1 ++ "in")

def iniWords (x : Input) : List Stem :=
  if eligible x then
    if (adjustments x).isEmpty then [plain x] else adjustments x
  else []

def OnIni (x : Input) (p : Stem) :=
  Ini x ∧ (Augment x p ∨
    ((¬ ∃ y, Augment x y) ∧ p = (.ini,x.base.stem.dropRight 1 ++ "in")))

-- The negative premise excludes every adjusted outcome.
theorem ini_iff (x : Input) (p : Stem) :
    p ∈ iniWords x ↔ Related x ∧ OnIni x p := by
  have empty : (adjustments x).isEmpty = true ↔ ¬ ∃ y, y ∈ adjustments x := by
    cases adjustments x <;> simp
  simp only [iniWords,List.mem_ite_nil_right,eligible_iff]
  by_cases h : Related x
  · by_cases a : ∃ y, Augment x y
    · have ne : ¬(adjustments x).isEmpty = true := by
        obtain ⟨q,ha⟩ := a
        exact fun he => empty.mp he ⟨q,(adjustments_iff ..).mpr ⟨h,ha⟩⟩
      rw [if_neg ne]
      simp [h,a,OnIni,adjustments_iff]
    · have no : ¬ Augment x p := fun hp => a ⟨p,hp⟩
      have e := empty.mpr (by simp [adjustments_iff,h,a])
      simp [h,e,a,OnIni,no,plain]
  · simp [h]

def stems (x : Input) :=
  (match x.base with
   | .simple w => named x w
   | _ => []) ++ iniWords x

def Licensed (x : Input) (p : Stem) :=
  Related x ∧ ((∃ w, x.base = .simple w ∧ Lexical x w p) ∨ OnIni x p)

theorem stems_iff (x : Input) (p : Stem) : p ∈ stems x ↔ Licensed x p := by
  cases h : x.base <;>
    simp only [stems,h,List.mem_append,named_iff,ini_iff,Licensed,and_or_left] <;> simp


/-! Inspect the last sound in the selected stem. Only a, i, u and n
can occur here. These four have identical IAST and SLP1 letters.
Only the i before n can lengthen here. -/

inductive Tip where
  | a | i | u | n
  deriving DecidableEq

def Tip.code : Tip → Char
  | .a => 'a' | .i => 'i' | .u => 'u' | .n => 'n'

def Tip.phone : Tip → B126.Phone
  | .a => .p .a | .i => .p .i | .u => .p .u | .n => .p .n

def tips (w : String) :=
  [Tip.a,.i,.u,.n].filter (fun t => w.data.getLast? == some t.code)

theorem tips_iff (w : String) (t : Tip) :
    t ∈ tips w ↔ w.data.getLast? = some t.code := by
  rw [tips,List.mem_filter,beq_iff_eq]
  exact and_iff_right (by cases t <;> simp)

def su (t : Tip) : LexicalChanges.LossSite :=
  ⟨[],t.phone,.neither,.su,false,.p .s,[],[t.phone]⟩

def lostSu (t : Tip) := LexicalChanges.loss68 (su t)

theorem lost_iff (t : Tip) : lostSu t = true ↔ t = .n := by
  rw [lostSu,LexicalChanges.exactEnding.iff_spec]
  cases t <;> unfold LexicalChanges.EndingLoss <;> decide

def longI (w : String) (t : Tip) :=
  w.data.dropLast.getLast?.any fun d =>
    NominalBases.extend ⟨⟨[],d,[t.code],['I',t.code]⟩,.su⟩

theorem long_iff (w : String) (t : Tip) :
    longI w t = true ↔ w.data.dropLast.getLast? = some 'i' ∧ t = .n := by
  unfold longI
  cases h : w.data.dropLast.getLast? with
  | none => simp
  | some d =>
    rw [Option.any_some,NominalBases.exactSu.iff_spec]
    cases t <;> simp [NominalBases.Member,StemLength.Lengthened,StemLength.Length,Tip.code]
    exact fun e => .inl e

/-- The input n now ends a pada precisely when su has gone.
The prefix is outside the two-sound window. -/
def loseN (t : Tip) :=
  WordEndings.dropN {front := [.ii], last := t.phone, pada := lostSu t, out := [.ii]}

-- connects: Panini.Certified.LexicalChanges | Panini.Certified.WordEndings | nasal_iff | Loss of the su residue makes the last stem consonant the final sound of a pada.
theorem nasal_iff (t : Tip) : loseN t = true ↔ t = .n := by
  rw [loseN,WordEndings.exactDropN.iff_spec]
  cases t <;> simp [WordEndings.DropNSpec,WordEndings.FinalN,lost_iff,Tip.phone]

def ru (w : String) : Pause.RuQuery :=
  ⟨w.data,'s',true,(w.data,.ru)⟩

def atPause (w : String) (t : Tip) :=
  let q := ru w
  !lostSu t && Pause.ruRun q &&
    Pause.visargaRun ⟨q.result.1,q.result.2,.pause,w.data ++ ['ḥ']⟩

-- connects: Panini.Certified.Pause | Panini.Certified.LexicalChanges | pause_iff | Only the surviving s of su can pass through tagged ru to visarga.
theorem pause_iff (w : String) (t : Tip) : atPause w t = true ↔ t ≠ .n := by
  simp [atPause,Pause.exactRu.iff_spec,Pause.exactVisarga.iff_spec,ru,
    Pause.Ru,Pause.Visarga,Pause.Environment,← Bool.not_eq_true,lost_iff]

def nasalWord (w : String) := String.mk (w.data.dropLast.dropLast ++ ['ī'])
def vowelWord (w : String) := String.mk (w.data ++ ['ḥ'])

def speak (w : String) (t : Tip) : Option String :=
  if longI w t && loseN t then some (nasalWord w)
  else if atPause w t then some (vowelWord w) else none

theorem speak_iff (w : String) (t : Tip) (y : String) :
    speak w t = some y ↔
      (t = .n ∧ w.data.dropLast.getLast? = some 'i' ∧ y = nasalWord w) ∨
      (t ≠ .n ∧ y = vowelWord w) := by
  by_cases h : t = .n <;>
    simp [speak,lost_iff,long_iff,nasal_iff,pause_iff,h,eq_comm (a := y)]

def nominative (w : String) := (tips w).filterMap (speak w)

def Inflected (w y : String) :=
  (w.data.getLast? = some 'n' ∧ w.data.dropLast.getLast? = some 'i' ∧
    y.data = w.data.dropLast.dropLast ++ ['ī']) ∨
  ((w.data.getLast? = some 'a' ∨ w.data.getLast? = some 'i' ∨
    w.data.getLast? = some 'u') ∧ y.data = w.data ++ ['ḥ'])

theorem nominative_iff (w y : String) : y ∈ nominative w ↔ Inflected w y := by
  simp only [nominative,List.mem_filterMap,tips_iff,speak_iff,Inflected]
  constructor
  · rintro ⟨t,h,(⟨rfl,d,rfl⟩|⟨ne,rfl⟩)⟩
    · exact .inl ⟨h,d,rfl⟩
    · refine .inr ⟨?_,rfl⟩
      cases t with
      | a => exact .inl h
      | i => exact .inr (.inl h)
      | u => exact .inr (.inr h)
      | n => contradiction
  · rintro (⟨h,d,e⟩ | ⟨l,e⟩)
    · exact ⟨.n,h,.inl ⟨rfl,d,congrArg String.mk e⟩⟩
    · have eq : y = vowelWord w := congrArg String.mk e
      rcases l with h|h|h
      · exact ⟨.a,h,.inr ⟨by decide,eq⟩⟩
      · exact ⟨.i,h,.inr ⟨by decide,eq⟩⟩
      · exact ⟨.u,h,.inr ⟨by decide,eq⟩⟩


/-! Every selected stem has one of the supported endings. Thus a
successful grant is never discarded by the finite terminal scan. -/

def Covered (w : String) :=
  (w.data.getLast? = some 'n' ∧ w.data.dropLast.getLast? = some 'i') ∨
  w.data.getLast? = some 'a' ∨ w.data.getLast? = some 'i' ∨ w.data.getLast? = some 'u'

private theorem lexical_end {x : Input} {w : String} {p : Stem} (h : Lexical x w p) :
    Covered p.2 := by
  rcases h with
    ⟨_,_,rfl⟩ | ⟨_,rfl⟩ |
    ⟨_,_,_,_,(⟨_,rfl⟩ | ⟨_,_,rfl|rfl⟩)⟩ | ⟨_,_,rfl⟩ |
    (⟨_,_,s⟩|⟨_,_,s⟩) | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
  all_goals try rcases s with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals unfold Covered; decide

theorem ending {x : Input} {p : Stem} (h : Licensed x p) : Covered p.2 := by
  rcases h.2 with ⟨_,_,e⟩ | ⟨_,(⟨_,_,(⟨_,rfl⟩|⟨_,rfl⟩)⟩|⟨_,rfl⟩)⟩
  · exact lexical_end e
  · unfold Covered; decide
  · unfold Covered; decide
  · left
    simp [show "in".data = ['i','n'] from rfl]

def run (x : Input) : List (Stem × String) :=
  (stems x).flatMap (fun p => (nominative p.2).map fun y => (p,y))

-- connects: Panini.Certified.MeasuresOfTime | Panini.Certified.NominalBases | run_iff | Nominative su lengthens the penult of the selected in stem, including the obligatory kuk forms.
-- connects: Panini.Certified.MeasuresOfTime | Panini.Certified.Pause | run_iff | Disparaged loquacity shifts the vāc derivatives to the vowel route with pausal visarga.
theorem run_iff (x : Input) (p : Stem) (y : String) :
    (p,y) ∈ run x ↔ Licensed x p ∧ Inflected p.2 y := by
  simp only [run,List.mem_flatMap,List.mem_map,Prod.mk.injEq,stems_iff,nominative_iff]
  constructor
  · rintro ⟨q,h,_,i,rfl,rfl⟩
    exact ⟨h,i⟩
  · rintro ⟨h,i⟩
    exact ⟨_,h,_,i,rfl,rfl⟩

theorem progress (x : Input) (p : Stem) :
    (∃ y, (p,y) ∈ run x) ↔ Licensed x p := by
  simp only [run_iff]
  constructor
  · exact fun ⟨_,h,_⟩ => h
  · intro h
    rcases ending h with ⟨n,i⟩|a
    · exact ⟨nasalWord p.2,h,.inl ⟨n,i,rfl⟩⟩
    · exact ⟨vowelWord p.2,h,.inr ⟨a,rfl⟩⟩


/-! Examples from the lexical contrasts in MeasuresOfTime and B108.
Inflected forms are predictions for the specified masculine reading. -/

private def observed (b : Base) : Input :=
  {base := b, bearer := 1, observations := [(1,b)]}

private def simple (w : String) := observed (.simple w)

theorem speaking :
    run {simple "vāc" with sense := .speech true false} =
      [((.gmini,"vāgmin"),"vāgmī")] ∧
    run {simple "vāc" with sense := .speech false true} =
      [((.gmini,"vāgmin"),"vāgmī")] ∧
    run {simple "vāc" with sense := .speech true true} =
      [((.alac,"vācāla"),"vācālaḥ"),((.atac,"vācāṭa"),"vācāṭaḥ")] := by
  decide

theorem lexical_controls :
    run {simple "rūpa" with sense := .struck} = [((.yap,"rūpya"),"rūpyaḥ")] ∧
    run (simple "rūpa") = [] ∧
    run (simple "ūrṇā") = [((.yus,"ūrṇāyu"),"ūrṇāyuḥ")] ∧
    run {simple "sva" with sense := .authority} = [((.amin,"svāmin"),"svāmī")] ∧
    run {simple "sva" with sense := .authority, bearer := 2} = [] := by
  decide

private def sick (w : String) : Input :=
  {simple w with reading := .disease, locus := .onLiving}

theorem disease_and_age :
    run (sick "vāta") = [((.kukIni,"vātakin"),"vātakī")] ∧
    run (sick "atisāra") = [((.kukIni,"atisārakin"),"atisārakī")] ∧
    run {sick "vāta" with locus := .bodyPart} = [] ∧
    run {sick "vāta" with observations := [(1,.simple "atisāra"),(2,.simple "vāta")]} = [] ∧
    run {observed (.ordinal "pañcama") with reading := .age, temporal := true} =
      [((.ini,"pañcamin"),"pañcamī")] ∧
    run {observed (.ordinal "pañcama") with reading := .age} = [] := by
  decide

theorem identical_spelling :
    run {observed (.dvandva "kaṭaka" "valaya") with locus := .onLiving} =
      [((.ini,"kaṭakavalayin"),"kaṭakavalayī")] ∧
    run {observed (.compound "kaṭaka" "valaya") with locus := .onLiving} = [] ∧
    run {observed (.dvandva "kaṭaka" "valaya") with locus := .elsewhere} = [] := by
  decide

theorem rare_forms :
    (run {simple "kam" with analysis := .water}).map Prod.snd =
      ["kambaḥ","kambhaḥ","kaṃyuḥ","kantiḥ","kantuḥ","kantaḥ","kaṃyaḥ"] ∧
    run {simple "śam" with analysis := .water} = [] ∧
    run (simple "vali") = [((.bha,"valibha"),"valibhaḥ")] ∧
    run {simple "aham" with analysis := .ego} = [((.yus,"ahaṃyu"),"ahaṃyuḥ")] ∧
    run {simple "aham" with analysis := .firstPerson} = [] := by
  decide

end Panini.Whole.PropertyHolder
