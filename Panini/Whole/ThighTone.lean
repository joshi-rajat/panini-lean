import Panini.Whole.FinalKap
import Panini.Whole.CompoundEnd
import Panini.Certified.AccentBases
import Panini.Certified.AccentDomains
import Panini.Certified.Consonants

/-!
# The two a's in saktha

Join two ordered nominal tokens on the external reading of 2.2.24.
CompoundEnd supplies both the effective samāsānta and its realization.
For anatomical sakthi the loss of i leaves one vowel in sakth and
one in the actual ṣac. Retaining the old pitch, accenting the stem of
the second member and accenting the affix have different consequences
at a following word. FaceTone handles other heads and the kap phase.
Here ṣac precedes that residual phase.

Kāśikā and Nyāsa, using the commentary headings for the numbering.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.113.htm
  The cart control lacks the anatomical sense. The Bālamanoramā explains
  the i loss in dīrghasaktha.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.121.htm
  Reserve nañ, dus and su for the separate ac and bare alternatives.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.163.htm
  The c-marker acts on the entire complex.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.198.htm
  The Nyāsa gives final accent for gaura and initial for cakra in isolation.
  Only gaura of these two admits retention here. The kra exception leaves
  the final accent of ṣac intact.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.199.htm
  Kāśikā, añjisaktham ālabheta. Nyāsa identifies the second member
  and the independent final accent of añji. Restrict the Vedic input to
  añji and use the optional saktha reading of AccentDomains.Veda.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.67.htm
  The contact experiments below are predictions, not quoted continuations.

Assume accurate SLP1 citation keys, the technical limb sense, a lexical
first-member contour and no other intervening prescriptions. The length
and presence of an independent accent are checked. The left member keeps
its vowel count across this consonantal joint. Restrict to non-feminine,
non-name uses whose inflection leaves both short a's and their primary
tones in place with no added nucleus, as in -as or -am. The following
vowel tier is supplied after any intervening segmental work. Only the
final a is inspected for dependent tone, before 1.2 recitation effects.
No general inflection, pitch assignment to the next word, phonetic
transcription or expansion of the Vedic inventory is asserted.
-/

namespace Panini.Whole.ThighTone

open Certified Batch PitchExceptions
open B132 (Pattern acute lows)
open B200 (Accent School Nucleus)

structure Input where
  pair : FinalKap.Input
  old : Pattern
  following : List Nucleus := []
  joined : Bool := true
  school : School := .common

def key (i : Input) := i.pair.left.1.key
def width (i : Input) := B143.vowels (key i)

def Scope (i : Input) :=
  i.pair.right.1.key = "sakTi" ∧ i.pair.before = [] ∧
  i.pair.a.feminine = false ∧ i.pair.name = false ∧
  (i.pair.vedic = false ∨ key i = "aYji") ∧
  i.old.length = width i ∧ ∃ t ∈ i.old, t ≠ .low

def Domain (i : Input) :=
  Scope i ∧ FinalKap.Valid i.pair ∧
    ¬ CompoundTails.FirstOfThree (key i) ∧ i.pair.a.svanga = true

def node (i : Input) : CompoundEnd.Input := ⟨FinalKap.frame i.pair,i.pair.a⟩
def edge (i : Input) := CompoundEnd.extension (node i) .limb

def suitable (i : Input) :=
  i.pair.right.1.key == "sakTi" && i.pair.before.isEmpty &&
  !i.pair.a.feminine && !i.pair.name && (!i.pair.vedic || key i == "aYji") &&
  i.old.length == width i && i.old.any (· != .low)

def admitted (i : Input) :=
  suitable i && FinalKap.valid i.pair && CompoundEnd.enabled (node i) .limb

theorem scope_iff (i : Input) : suitable i = true ↔ Scope i := by
  simp only [suitable,Scope,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    List.isEmpty_iff,Bool.not_eq_true',List.any_eq_true,bne_iff_ne,and_assoc]

/-- Recover the licence for the actual attached node, including the
marker deletion and junction evidence of the winning derivation. -/
theorem limb_iff (i : Input) (r : i.pair.right.1.key = "sakTi") :
    CompoundEnd.enabled (node i) .limb = true ↔
      ¬ CompoundTails.FirstOfThree (key i) ∧ i.pair.a.svanga = true := by
  have free : CompoundEnd.Free (node i) .limb := by
    simp [CompoundEnd.Free,CompoundEnd.Better]
  have realization := (CompoundEnd.spell_iff (edge i) _).mp rfl
  have license := (CompoundEnd.attached_criterion (node i) .limb).symm
  rw [CompoundEnd.complete] at license
  have added : CompoundTails.Added
      ⟨(node i).f,CompoundEnd.present (node i) (edge i),CompoundEnd.features (node i)⟩
      CompoundTails.sac :=
    ⟨rfl,(CompoundSuffixes.extension_iff (node i).f CompoundTails.sac _).mp rfl⟩
  unfold edge at realization added
  simp only [free,realization,and_true] at license
  rw [license]
  simp only [CompoundEnd.Evidence,CompoundTails.limbsSpec,added,and_true]
  change (¬ (i.pair.right.1.key = "sakTi" ∧ CompoundTails.FirstOfThree (key i)) ∧
    CompoundsFinal.Kind.bahu = .bahu ∧ i.pair.a.svanga = true ∧
    (i.pair.right.1.key = "sakTi" ∨ i.pair.right.1.key = "akzi")) ↔ _
  simp [r]

-- connects: Panini.Whole.FinalKap | Panini.Whole.CompoundEnd | admitted_iff | The very tokens standing in an external relation must admit anatomical ṣac outside the special ac inventory.
theorem admitted_iff (i : Input) : admitted i = true ↔ Domain i := by
  simp only [admitted,Bool.and_eq_true,scope_iff,FinalKap.valid_iff,Domain,and_assoc]
  exact and_congr_right fun h => and_congr_right fun _ => limb_iff i h.1

/-- Feed the exposed remainder and the surviving suffix vowel to the
pitch tier. A homophonous ac has no ṣac provenance. -/
def form (i : Input) : Form :=
  let e := edge i
  let r := CompoundEnd.spell e
  {left := key i,right := e.stem,kind := .bahu,second := String.mk r.body,
   ending := if e.affix == some .sac && r.ending == [B008.oral .a] then .sac else .none,
   old := i.old,vedic := i.pair.vedic}

theorem actual (i : Input) (h : Scope i) : Saktha (form i) := by
  have e : edge i = ⟨"sakTi",some .sac,none⟩ := by
    change CompoundEnd.Edge.mk i.pair.right.1.key (some .sac) none = _
    rw [h.1]
  unfold form
  rw [e]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Inspect the final consonant of the original marked affix. -/
def cSite (m : CompoundEnd.Mark) : ItMarkers.Site :=
  {domain := .affix true false,text := CompoundEnd.teaching m,pos := 2,
   span := [.c (.stop .palatal .voiceless)]}

def hasC (i : Input) :=
  (edge i).affix.any fun m => ItMarkers.atEnd .mark (cSite m)

theorem marker (i : Input) : hasC i = true := by
  change ItMarkers.atEnd .mark (cSite .sac) = true
  apply (ItMarkers.exactFinal.iff_spec _).mpr
  refine ⟨rfl,by decide,.stop .palatal .voiceless,?_,?_⟩
  · exact ⟨[.c .ss,B008.oral .a],rfl,rfl,rfl⟩
  · rintro ⟨⟨_,h⟩,_⟩
    cases h

def complex (i : Input) : AccentBases.Form :=
  {base := (form i).first ++ (form i).second,ending := (form i).ending.sound,
   taddhita := true,markers := if hasC i then ['c'] else []}

def finalHigh (i : Input) := acute (width i + 1) 0
def retained (i : Input) : Pattern := i.old ++ [.low,.low]
def innerHigh (i : Input) := acute (width i) 1

private theorem size (i : Input) (h : Scope i) :
    total (form i) = width i + 2 ∧ AccentBases.size (complex i) = width i + 2 := by
  obtain ⟨_,_,s,e⟩ := actual i h
  constructor
  · rw [total,stem,middle,s,e]
    rfl
  · have splitSize (a b : String) :
        B132.nuclei (a ++ b) = B132.nuclei a + B132.nuclei b := by
      simp [B132.nuclei,List.filter_append]
    simp only [AccentBases.size,complex,splitSize,s,e]
    rfl

-- connects: Panini.Whole.CompoundEnd | Panini.Certified.AccentBases | cit_iff | The retained marker of the same realized ṣac places the default high on the suffix vowel after the stem cut.
theorem cit_iff (i : Input) (h : Scope i) (p : Pattern) :
    AccentBases.cit ⟨complex i,p⟩ = true ↔ p = finalHigh i := by
  rw [AccentBases.exactCit.iff_spec]
  have c : 'c' ∈ (complex i).markers := by simp [complex,marker]
  have v : (complex i).elided = false := rfl
  simp only [AccentBases.Cit,c,v,true_and,AccentBases.Ult,AccentBases.Peak,
    (size i h).2,finalHigh]
  simp [Nat.add_sub_cancel_left]

private theorem end_iff (i : Input) (h : Scope i) (p : Pattern) :
    EndCompound ⟨form i,p⟩ ↔ p = finalHigh i := by
  simp [EndCompound,High,(size i h).1,finalHigh]

private theorem start_iff (i : Input) (h : Scope i) (p : Pattern) :
    High ⟨form i,p⟩ (front (form i) + 1) ↔ p = innerHigh i := by
  have f : front (form i) = width i := rfl
  simp [High,(size i h).1,f,innerHigh,Nat.add_sub_cancel_left]

private theorem old_iff (i : Input) (h : Scope i) (p : Pattern) :
    Keep ⟨form i,p⟩ ↔ p = retained i := by
  obtain ⟨_,_,s,e⟩ := actual i h
  obtain ⟨_,_,_,_,_,len,peak⟩ := h
  have n : middle (form i) + B143.vowels (form i).ending.sound = 2 := by
    rw [middle,s,e]
    rfl
  constructor
  · rintro ⟨_,_,ts,eq,l,lo⟩
    have et : ts = [.low,.low] := by
      change ts = List.replicate 2 .low
      exact List.eq_replicate_iff.mpr ⟨l.trans n,lo⟩
    exact eq.trans (congrArg _ et)
  · rintro rfl
    exact ⟨len,peak,[.low,.low],rfl,n.symm,by simp⟩

/-- The c-marker governs the final site. For any other site consult the
optional reading in the appropriate register. -/
def accepts (i : Input) (p : Pattern) :=
  let q : Ask := ⟨form i,p⟩
  if endCompound q then AccentBases.cit ⟨complex i,p⟩
  else if i.pair.vedic then AccentDomains.Veda.recite q else thigh q

def Primary (i : Input) (p : Pattern) : Prop :=
  p = finalHigh i ∨ (¬ Kra (key i) ∧ p = retained i) ∨
  (i.pair.vedic = true ∧ p = innerHigh i)

theorem accepts_iff (i : Input) (h : Scope i) (p : Pattern) :
    accepts i p = true ↔ Primary i p := by
  have k : (form i).first = key i := rfl
  have v : (form i).vedic = i.pair.vedic := rfl
  have ord : thigh ⟨form i,p⟩ = true ↔
      ¬ Kra (key i) ∧ (p = finalHigh i ∨ p = retained i) := by
    simp only [exactThigh.iff_spec,Thigh,actual i h,k,end_iff i h,old_iff i h,true_and]
  have ved : AccentDomains.Veda.recite ⟨form i,p⟩ = true ↔
      i.pair.vedic = true ∧
      (p = innerHigh i ∨ p = finalHigh i ∨ (¬ Kra (key i) ∧ p = retained i)) := by
    simp only [AccentDomains.Veda.exactRecite.iff_spec,AccentDomains.Veda.Recite,
      actual i h,v,k,end_iff i h,old_iff i h,start_iff i h,true_and]
  simp only [accepts,compound_iff,end_iff i h,Primary]
  by_cases a : p = finalHigh i
  · rw [if_pos a,cit_iff i h]
    exact iff_of_true a (.inl a)
  · cases b : i.pair.vedic <;> simp [a,b,ord,ved,or_comm]

def pool (i : Input) := [finalHigh i,retained i,innerHigh i]

def contours (i : Input) :=
  if admitted i then (pool i).filter (accepts i) else []

-- connects: Panini.Whole.CompoundEnd | Panini.Certified.PitchExceptions | contours_iff | The realized limb affix licenses the final and inherited contours, with the kra exclusion affecting retention alone.
-- connects: Panini.Whole.FinalKap | Panini.Certified.AccentDomains | contours_iff | The Vedic token group contributes a possible high on sakth itself, distinct from the surviving suffix vowel.
theorem contours_iff (i : Input) (p : Pattern) :
    p ∈ contours i ↔ Domain i ∧ Primary i p := by
  by_cases d : Domain i
  · simp only [contours,admitted_iff,d,if_true,List.mem_filter,accepts_iff i d.1,true_and]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    rcases h with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [pool]
  · simp [contours,admitted_iff,d]

/-! A veto and an ineligible low agree acoustically at this step.
Keep the distinction until projection to the heard terminal tone. -/

inductive Result where
  | unchanged (a : Accent)
  | dependent
  | blocked
  deriving DecidableEq, Repr

def Result.heard : Result → Accent
  | .unchanged a => a
  | .dependent => .svarita
  | .blocked => .anudatta

def Barrier (i : Input) :=
  i.joined = true ∧ i.school = .common ∧
    ∃ v vs, i.following = v :: vs ∧ (v.tone = .udatta ∨ v.tone = .svarita)

def shortA (a : Accent) : Nucleus := ⟨.a,.short,a,false⟩

def window (i : Input) (b c z : Accent) : Consonants.Pitch :=
  ⟨[shortA b],shortA c,if i.joined then i.following else [],i.school,shortA z⟩

def listen (i : Input) (b c : Accent) : Result :=
  if Consonants.shieldRun (window i b c c) then .blocked
  else if Consonants.pitchRun (window i b c .svarita) then .dependent
  else .unchanged c

private theorem eligible (i : Input) (b c z : Accent) :
    Consonants.Eligible (window i b c z) ↔ b = .udatta ∧ c = .anudatta := by
  simp [Consonants.Eligible,Consonants.NextIs,window,shortA]

private theorem shield (i : Input) (b c z : Accent) :
    Consonants.Shield (window i b c z) ↔ Barrier i := by
  cases t : i.joined <;> cases e : i.following <;>
    simp [Consonants.Shield,Consonants.NextIs,window,Barrier,t,e]

private theorem veto_iff (i : Input) (b c : Accent) :
    Consonants.shieldRun (window i b c c) = true ↔
      (b = .udatta ∧ c = .anudatta) ∧ Barrier i := by
  rw [Consonants.exactPitchVeto.iff_spec,Consonants.ShieldSpec,eligible,shield]
  exact and_congr_right fun _ => ⟨And.left,fun h => ⟨h,rfl⟩⟩

private theorem fall_iff (i : Input) (b c : Accent) :
    Consonants.pitchRun (window i b c .svarita) = true ↔
      (b = .udatta ∧ c = .anudatta) ∧ ¬ Barrier i := by
  rw [Consonants.exactPitch.iff_spec,Consonants.PitchSpec,eligible,shield]
  exact and_congr_right fun _ => ⟨And.left,fun h => ⟨h,rfl⟩⟩

def sound : B132.Tone → Accent
  | .udatta => .udatta
  | .low => .anudatta
  | .svarita => .svarita

def terminal (i : Input) (p : Pattern) :=
  match p.reverse with
  | c :: b :: _ => listen i (sound b) (sound c)
  | _ => .unchanged .anudatta

theorem onFinal (i : Input) : terminal i (finalHigh i) = .unchanged .udatta := by
  have e : finalHigh i = lows (width i) ++ [.low,.udatta] := by
    simp [finalHigh,acute,lows,List.replicate_succ']
  rw [e]
  simp [terminal,listen,sound,veto_iff,fall_iff]

theorem onRetained (i : Input) : terminal i (retained i) = .unchanged .anudatta := by
  simp [terminal,retained,listen,sound,veto_iff,fall_iff]

def Dependent (i : Input) (z : Result) :=
  (Barrier i ∧ z = .blocked) ∨ (¬ Barrier i ∧ z = .dependent)

theorem onInner (i : Input) (z : Result) :
    terminal i (innerHigh i) = z ↔ Dependent i z := by
  have e : innerHigh i = lows (width i) ++ [.udatta,.low] := rfl
  rw [e]
  by_cases b : Barrier i <;>
    simp [terminal,listen,sound,veto_iff,fall_iff,Dependent,b] <;> exact eq_comm

/-- Independent contour and terminal event matching criterion. -/
def Evidence (i : Input) (p : Pattern) (z : Result) :=
  Domain i ∧
    ((p = finalHigh i ∧ z = .unchanged .udatta) ∨
     (¬ Kra (key i) ∧ p = retained i ∧ z = .unchanged .anudatta) ∨
     (i.pair.vedic = true ∧ p = innerHigh i ∧ Dependent i z))

def run (i : Input) := (contours i).map fun p => (p,terminal i p)

-- connects: Panini.Certified.AccentDomains | Panini.Certified.Consonants | complete | Only the high on the first a of saktha puts the second a within reach of the school-dependent outer veto.
-- connects: Panini.Certified.PitchExceptions | Panini.Certified.Consonants | complete | Retaining the first member leaves two lows in the suffix complex, so the final vowel cannot undergo dependent svarita.
theorem complete (i : Input) (p : Pattern) (z : Result) :
    (p,z) ∈ run i ↔ Evidence i p z := by
  rw [run,List.mem_map]
  constructor
  · rintro ⟨q,m,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨d,h⟩ := (contours_iff i q).mp m
    refine ⟨d,?_⟩
    rcases h with rfl | ⟨k,rfl⟩ | ⟨v,rfl⟩
    · exact .inl ⟨rfl,onFinal i⟩
    · exact .inr (.inl ⟨k,rfl,onRetained i⟩)
    · exact .inr (.inr ⟨v,rfl,(onInner i _).mp rfl⟩)
  · rintro ⟨d,h⟩
    refine ⟨p,(contours_iff i _).mpr ⟨d,?_⟩,Prod.ext rfl ?_⟩
    · rcases h with ⟨eq,_⟩ | ⟨k,eq,_⟩ | ⟨v,eq,_⟩
      · exact .inl eq
      · exact .inr (.inl ⟨k,eq⟩)
      · exact .inr (.inr ⟨v,eq⟩)
    · change terminal i p = z
      rcases h with ⟨rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,s⟩
      · exact onFinal i
      · exact onRetained i
      · exact (onInner i z).mpr s

theorem progress (i : Input) : Domain i ↔ ∃ p z, Evidence i p z := by
  exact ⟨fun d => ⟨_,_,d,.inl ⟨rfl,rfl⟩⟩,fun ⟨_,_,h,_⟩ => h⟩

def grammar : Pass Input Pattern Result :=
  ⟨Domain,Evidence,run,complete,progress⟩

theorem continues (i : Input) (p : Pattern) (h : p ∈ contours i) :
    (p,terminal i p) ∈ grammar.run i :=
  List.mem_map.mpr ⟨p,h,rfl⟩

theorem productive (i : Input) : Domain i ↔ run i ≠ [] :=
  grammar.productive i

/-- No open-ended search. The tests on tokens, vowels and pitch use
finite lists. At most three primary candidates reach a terminal window. -/
theorem bound (i : Input) : (run i).length ≤ 3 := by
  rw [run,List.length_map,contours]
  split
  · exact List.length_filter_le _ _
  · decide

def heard (i : Input) := (grammar.outputs i).map Result.heard

/-- Eliminate the primary contour. A low can be retained or caused by
a veto. The independent final high survives every boundary. -/
-- connects: Panini.Whole.CompoundEnd | Panini.Certified.Consonants | heard_iff | Characterize all audible final accents of an anatomical sakthi bahuvrīhi by the left ending, register, connected next nucleus and school.
theorem heard_iff (i : Input) (a : Accent) :
    a ∈ heard i ↔ Domain i ∧
      (a = .udatta ∨
       (a = .anudatta ∧ (¬ Kra (key i) ∨ (i.pair.vedic = true ∧ Barrier i))) ∨
       (a = .svarita ∧ i.pair.vedic = true ∧ ¬ Barrier i)) := by
  rw [heard,List.mem_map]
  constructor
  · rintro ⟨z,m,rfl⟩
    obtain ⟨_,d,h⟩ := (grammar.realizes i z).mp m
    refine ⟨d,?_⟩
    rcases h with ⟨_,rfl⟩ | ⟨k,_,rfl⟩ | ⟨v,_,⟨b,rfl⟩|⟨b,rfl⟩⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨rfl,.inl k⟩)
    · exact .inr (.inl ⟨rfl,.inr ⟨v,b⟩⟩)
    · exact .inr (.inr ⟨rfl,v,b⟩)
  · rintro ⟨d,rfl|⟨rfl,k|⟨v,b⟩⟩|⟨rfl,v,b⟩⟩
    · exact ⟨.unchanged .udatta,(grammar.realizes ..).mpr ⟨_,d,.inl ⟨rfl,rfl⟩⟩,rfl⟩
    · exact ⟨.unchanged .anudatta,(grammar.realizes ..).mpr
        ⟨_,d,.inr (.inl ⟨k,rfl,rfl⟩)⟩,rfl⟩
    · exact ⟨.blocked,(grammar.realizes ..).mpr
        ⟨_,d,.inr (.inr ⟨v,rfl,.inl ⟨b,rfl⟩⟩)⟩,rfl⟩
    · exact ⟨.dependent,(grammar.realizes ..).mpr
        ⟨_,d,.inr (.inr ⟨v,rfl,.inr ⟨b,rfl⟩⟩)⟩,rfl⟩

private def pair (l : String) (p : Pattern) : Input :=
  {pair := {left := (⟨1,l,some .nom⟩,5),right := (⟨2,"sakTi",some .nom⟩,5),
            target := 6,links := [(5,6,.gen)],a := {svanga := true}},old := p}

private def gaura := pair "gOra" [.low,.udatta]
private def cakra := pair "cakra" [.udatta,.low]
private def anji : Input := {pair "aYji" [.low,.udatta] with pair.vedic := true}

/-- Source contrast, recording the four primary nuclei and the eighth
chapter event on the last. -/
theorem contrast :
    run gaura = [([.low,.low,.low,.udatta],.unchanged .udatta),
                 ([.low,.udatta,.low,.low],.unchanged .anudatta)] ∧
    run cakra = [([.low,.low,.low,.udatta],.unchanged .udatta)] ∧
    ([.udatta,.low,.low,.low],.unchanged .anudatta) ∉ run cakra := by
  decide +kernel

/-- The cited Vedic primary choice. Further boundary conditions here
are controlled experiments, with the same selected contour. -/
theorem boundary_contrast :
    let p : Pattern := [.low,.low,.udatta,.low]
    let next := {anji with following := [shortA .udatta]}
    (p,.dependent) ∈ run anji ∧
    (p,.blocked) ∈ run next ∧
    .svarita ∉ heard next ∧ .anudatta ∈ heard next ∧
    (p,.dependent) ∈ run {next with joined := false} ∧
    (p,.dependent) ∈ run {next with school := .galava} ∧
    (p,.blocked) ∈ run {next with following := [shortA .svarita]} ∧
    (p,.dependent) ∈ run {next with following := [shortA .anudatta]} ∧
    (p,.dependent) ∉ run {anji with pair.vedic := false} := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem controls :
    run {pair "dIrGa" [.udatta,.low] with pair.a.svanga := false} = [] ∧
    run (pair "su" [.udatta]) = [] ∧
    run {gaura with pair.links := [(5,6,.nom)]} = [] ∧
    run {gaura with pair.right.1.key := "akzi"} = [] ∧
    run {gaura with old := [.low,.low]} = [] := by
  decide +kernel

end Panini.Whole.ThighTone
