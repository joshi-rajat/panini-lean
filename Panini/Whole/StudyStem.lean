import Panini.Whole.PastContext
import Panini.Whole.Agreement
import Panini.Certified.RootChanges
import Panini.Certified.PastStems
import Panini.Certified.Absolutives
import Panini.Certified.Retention
import Panini.Certified.VerbAlternation
import Panini.Certified.EndingChanges
import Panini.Certified.SibilantLimits
import Panini.Certified.Consonants

/-!
# Both sigmatic aorists of adhi + iṅ in the middle

Ordinary agentive third person, one unmodified numerical controller,
simple iṅ in study with the single preverb adhi. The output is the
unaccented verb alone. The time and indexed particle assumptions are
those of PastContext. We project *only* the luṅ history, including where
māṅ with sma also licenses laṅ. We assume the middle series, the
ordinary aniṭ sic analysis, no special replacement of cli and no other
lexical or discourse overrides. The markers and audible part of sic are
given by its lexical analysis. No lṛṅ, Vedic options, causative, motion
roots, perfect or inference of a dictionary entry from bare i.

Kāśikā on 2.4.50 explicitly connects 1.2.1 and 6.4.66 and gives the
two three-member series. The retained branch has guṇa before the
augment junction. The unaugmented predictions combine these readings
with 6.4.74. No claim of independent attestation for the latter.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
* https://avg-sanskrit.org/sutras/2-4-50.html (preverb, middle, cli, sic and aniṭ)
* https://sanskritvidya.com/panini/2/4/50 (Prakriyāsarvasva on guṇa)
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
-/

namespace Panini.Whole.StudyStem
open Batch Certified Grammar
open B018 (Vacana)
open B126 (Phone)
open Sandhi (basic)

structure Input where
  root : RootChanges.Root
  preverbs : List String
  count : Nat
  event : Nat
  time : Tense.Calendar
  words : List PastContext.Token := []

inductive Route where
  | substitute | retain
  deriving DecidableEq

structure Frame where
  route : Route
  number : Vacana
  bare : Bool
  deriving DecidableEq

/-- The raw i is deliberately unavailable as a finished allomorph.
Only the tense and particle tests of PastContext are used here. -/
def scene (x : Input) : PastContext.Input :=
  ⟨x.event,x.words,x.time,fun _ => ⟨.p .i,[]⟩⟩

def Linked (x : Input) :=
  ∃ l r, x.words = l ++ PastContext.Token.mang x.event :: r

def Occasion (x : Input) :=
  Linked x ∨ (Tense.Past x.time ∧ ¬ Tense.Earlier x.time)

def Domain (x : Input) :=
  x.root = .iNg ∧ x.preverbs = ["adhi"] ∧ Occasion x ∧ 0 < x.count

def chosen (x : Input) :=
  (PastContext.select (scene x)).contains .aorist

theorem chosen_iff (x : Input) : chosen x = true ↔ Occasion x := by
  rw [chosen,List.contains_iff_mem,PastContext.select_iff]
  rfl

theorem number_iff (k : Nat) (n : Vacana) :
    Personal.number k = some n ↔ Personal.CountFits k n := by
  have h := Personal.controller_iff ⟨0,k⟩ none .prathama n
  simpa [Personal.controller,B018.agree] using h

theorem has_number (k : Nat) : 0 < k ↔ ∃ n, Personal.CountFits k n := by
  constructor
  · intro hk
    by_cases one : k = 1
    · exact ⟨.eka,one⟩
    by_cases two : k = 2
    · exact ⟨.dvi,two⟩
    exact ⟨.bahu,show 3 ≤ k by omega⟩
  · rintro ⟨n,h⟩
    cases n <;> simp only [Personal.CountFits] at h <;> omega

def sicDesignation : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,markers := ['i','c'],out := [.ardhadhatuka]}

def ardha := Absolutives.assigns sicDesignation .ardhadhatuka

theorem ardha_true : ardha = true :=
  (Absolutives.exactRemainder.iff_spec _).mpr ⟨rfl,rfl,by decide,rfl⟩

def change (x : Input) (r : Route) : RootChanges.Query :=
  {root := x.root,first := if chosen x then .lung else .other,
   edit := if r = .substitute then .gaNg else .keep,ardha := ardha,pada := .atmane}

def offers (x : Input) (r : Route) :=
  x.preverbs == ["adhi"] && RootChanges.study .aoristOrConditional (change x r)

-- connects: Panini.Whole.PastContext | Panini.Certified.RootChanges | offers_iff | Only an available luṅ history exposes both choices at the preverb-qualified iṅ site.
theorem offers_iff (x : Input) (r : Route) :
    offers x r = true ↔ x.root = .iNg ∧ x.preverbs = ["adhi"] ∧ Occasion x := by
  rw [offers,Bool.and_eq_true,beq_iff_eq,RootChanges.exactStudyLungLrng.iff_spec,
    RootChanges.studyOptional,← chosen_iff]
  cases r <;> cases h : chosen x <;> simp [change,h,ardha_true,and_comm]

def stage (x : Input) (n : Vacana) (r : Route) : Frame :=
  ⟨r,n,PastContext.prohibit (scene x)⟩

def beginRun (x : Input) : List (Route × Frame) :=
  (Personal.number x.count).toList.flatMap fun n =>
    ([Route.substitute,.retain].filter (offers x)).map fun r => (r,stage x n r)

def Begins (x : Input) (r : Route) (f : Frame) :=
  x.root = .iNg ∧ x.preverbs = ["adhi"] ∧ Occasion x ∧
  Personal.CountFits x.count f.number ∧ f.route = r ∧ (f.bare = true ↔ Linked x)

theorem stage_iff (x : Input) (r : Route) (f : Frame) :
    Begins x r f ↔ Domain x ∧ Personal.number x.count = some f.number ∧
      f = stage x f.number r := by
  have hb : PastContext.prohibit (scene x) = true ↔ Linked x := PastContext.prohibit_iff _
  have hp : Personal.CountFits x.count f.number → 0 < x.count :=
    fun h => (has_number x.count).mpr ⟨f.number,h⟩
  rw [Begins,Domain,number_iff,← hb]
  rcases f with ⟨v,n,b⟩
  have eq : (b = true ↔ PastContext.prohibit (scene x) = true) ↔
      b = PastContext.prohibit (scene x) := by
    cases b <;> cases PastContext.prohibit (scene x) <;> decide
  simp only [stage,Frame.mk.injEq,eq,true_and]
  exact ⟨fun ⟨a,c,d,h,k⟩ => ⟨⟨a,c,d,hp h⟩,h,k⟩,
    fun ⟨⟨a,c,d,_⟩,h,k⟩ => ⟨a,c,d,h,k⟩⟩

theorem begin_iff (x : Input) (r : Route) (f : Frame) :
    (r,f) ∈ beginRun x ↔ Begins x r f := by
  rw [stage_iff]
  simp only [beginRun,List.mem_flatMap,Option.mem_toList,List.mem_map,
    List.mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨n,hn,v,⟨_,hv⟩,rfl,rfl⟩
    obtain ⟨a,b,c⟩ := (offers_iff x v).mp hv
    exact ⟨⟨a,b,c,(has_number _).mpr ⟨n,(number_iff ..).mp hn⟩⟩,hn,rfl⟩
  · rintro ⟨⟨a,b,c,_⟩,h,k⟩
    exact ⟨f.number,h,r,⟨by cases r <;> simp,(offers_iff ..).mpr ⟨a,b,c⟩⟩,rfl,k.symm⟩

theorem both_start (x : Input) (r : Route) : Domain x ↔ ∃ f, Begins x r f := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := (has_number _).mp h.2.2.2
    exact ⟨stage x n r,(stage_iff ..).mpr ⟨h,(number_iff ..).mpr hn,rfl⟩⟩
  · rintro ⟨f,h⟩
    exact ((stage_iff ..).mp h).1

def start : Pass Input Route Frame where
  accepts := Domain
  allows := Begins
  run := beginRun
  checked := begin_iff
  progress := by
    intro x
    exact ⟨fun h => ⟨.substitute,(both_start x _).mp h⟩,
      fun ⟨r,k⟩ => (both_start x r).mpr k⟩

/-! ## The changed lexical entry survives through the sign change. -/

def num : Vacana → PastStems.Number
  | .eka => .sg | .dvi => .du | .bahu => .pl

def emptySite (f : Frame) : PastStems.Input :=
  {root := .lex (if f.route = .substitute then "gāṅ.fromIṅ" else "iṅ.study"),
   form := if f.route = .substitute then .vocalized [.c "g"] .longA []
           else .vocalized [] .i [],
   preverbs := ["adhi"],gana := .ad,current := none,
   next := .lung .middle .third (num f.number)}

def occupied (f : Frame) (w : PastStems.Word) : PastStems.Input :=
  {emptySite f with
   root := w.source,preverbs := w.preverbs,current := some w.slot,next := w.next}

def signs (f : Frame) : List PastStems.Word :=
  (PastStems.cli (emptySite f)).flatMap fun w => PastStems.sic (occupied f w)

def signed (f : Frame) := (PastStems.trial (emptySite f) .sic).out

private theorem emits (x : PastStems.Input) (w : PastStems.Word) (s : PastStems.Marker) :
    PastStems.Gives ⟨x,w⟩ s ↔ w = (PastStems.trial x s).out :=
  (PastStems.shape_iff ⟨x,w⟩ (PastStems.spell x.form) [] s none).symm

theorem signs_iff (f : Frame) (w : PastStems.Word) :
    w ∈ signs f ↔ w = signed f := by
  have a (t : PastStems.Word) :
      t ∈ PastStems.cli (emptySite f) ↔ t = (PastStems.trial (emptySite f) .cli).out := by
    rw [← PastStems.run_iff PastStems.cli ⟨emptySite f,t⟩,
      PastStems.exactCli.iff_spec,PastStems.Cli,emits]
    exact and_iff_right_of_imp (fun _ => ⟨.middle,.third,num f.number,rfl⟩) |>.trans
      (and_iff_right rfl)
  rw [signs,List.mem_flatMap]
  simp only [a,exists_eq_left]
  let y := occupied f (PastStems.trial (emptySite f) .cli).out
  have b : PastStems.Replacing y := ⟨⟨.middle,.third,num f.number,rfl⟩,rfl⟩
  change w ∈ PastStems.sic y ↔ _
  rw [← PastStems.run_iff PastStems.sic ⟨y,w⟩,
    PastStems.exactSic.iff_spec,PastStems.Sic,and_iff_right b,emits]
  rfl

def transfer (w : PastStems.Word) : Retention.Request :=
  {left := [some (if w.source = .lex "gāṅ.fromIṅ"
    then ⟨.gaForIng,.g,[.a],.other⟩ else ⟨.other,.i,[],.other⟩)],
   suffix := if w.slot = .sic then .sic else .other,front := .ordinary .s,
   markers := [.i,.c],pada := some .atmane,result := .asNg}

-- connects: Panini.Certified.PastStems | Panini.Certified.Retention | transferred | The sign is installed on the same root token and only the gāṅ substitute confers ṅit behaviour on it.
theorem transferred (f : Frame) (w : PastStems.Word) (h : w ∈ signs f) :
    Retention.fromGroup (transfer w) = true ↔ f.route = .substitute := by
  rw [(signs_iff ..).mp h,Retention.exactGroup.iff_spec,Retention.groupSpec]
  constructor
  · rintro ⟨⟨l,r,e,entry⟩,_⟩
    have last := congrArg List.getLast? e
    cases hf : f.route with
    | substitute => rfl
    | retain =>
      simp [transfer,signed,PastStems.trial,PastStems.execute,PastStems.shape,emptySite,hf] at last
      subst r
      simp at entry
  · intro hf
    refine ⟨⟨[],⟨.gaForIng,.g,[.a],.other⟩,?_,.inl rfl⟩,by simp [transfer],
      by simp [transfer],rfl⟩
    simp [transfer,signed,PastStems.trial,PastStems.execute,PastStems.shape,emptySite,hf]

/-- The same transferred marker feeds incompatible environments.
The phoneme sequence and origin are projected from the actual sic word. -/
def left (w : PastStems.Word) := if w.left = [.c "g",.v .longA] then ['g'] else []
def last (w : PastStems.Word) := if w.left = [.c "g",.v .longA] then 'A' else 'i'

def iTrial (w : PastStems.Word) (ng : Bool) : StemChanges.LongSite :=
  {left := left w,last := last w,
   entry := if w.source = .lex "gāṅ.fromIṅ" then .gangIng else .other,
   following := {tag := .other,sounds := ['s'],marks := if ng then ['N'] else [],
                  secondary := ardha},out := left w ++ ['I']}

def eTrial (w : PastStems.Word) (ng : Bool) : VerbAlternation.Site :=
  {left := left w,trial := last w,right := [],
   a := {cls := if ardha then .ardha else .other,text := ['s'],
         marks := if ng then [.ng] else []},out := left w ++ B175.guna (last w)}

def grade (w : PastStems.Word) : Option (List Char) :=
  let ng := Retention.fromGroup (transfer w)
  if StemChanges.ghuI (iTrial w ng) then some (iTrial w ng).out
  else if VerbAlternation.regularRun (eTrial w ng) then some (eTrial w ng).out
  else none

def basis : Route → List Char
  | .substitute => ['g','I']
  | .retain => ['e']

-- connects: Panini.Certified.Retention | Panini.Certified.StemChanges | grade_eq | The ṅit transfer supplies the missing condition for 6.4.66 on the marked gāṅ origin.
-- connects: Panini.Certified.Retention | Panini.Certified.VerbAlternation | grade_eq | Declining replacement leaves final i directly exposed to ordinary guṇa in the middle series.
theorem grade_eq (f : Frame) (w : PastStems.Word) (h : w ∈ signs f) :
    grade w = some (basis f.route) := by
  have tr := transferred f w h
  rw [grade]
  rw [(signs_iff ..).mp h] at tr ⊢
  rcases f with ⟨r,n,b⟩
  cases r with
  | substitute =>
    rw [tr.mpr rfl]
    have ok : StemChanges.ghuI (iTrial (signed ⟨.substitute,n,b⟩) true) = true := by
      apply (StemChanges.exactGhuI.iff_spec _).mpr
      refine ⟨⟨rfl,ardha_true,.inr (.head _),⟨'s',[],rfl,?_⟩⟩,?_,rfl⟩
      · exact .inl (.inr (by decide))
      · simp [StemChanges.Group,iTrial,signed,PastStems.trial,PastStems.execute,
          PastStems.shape,emptySite]
    rw [ok]
    rfl
  | retain =>
    rw [Bool.eq_false_iff.mpr (mt tr.mp (by simp))]
    have no : StemChanges.ghuI (iTrial (signed ⟨.retain,n,b⟩) false) ≠ true := by
      rw [Ne,StemChanges.exactGhuI.iff_spec]
      intro k
      exact (by decide : 'i' ≠ 'A') k.1.1
    have yes : VerbAlternation.regularRun (eTrial (signed ⟨.retain,n,b⟩) false) = true := by
      apply (VerbAlternation.exactRegular.iff_spec _).mpr
      exact ⟨⟨.inr rfl,by simp [eTrial],by simp [eTrial],by simp [eTrial],
        by simp [eTrial]⟩,rfl,⟨['e'],.inl ⟨.inl rfl,rfl⟩,rfl⟩⟩
    rw [if_neg no,if_pos yes]
    rfl

/-! ## Feeding actual hosts to the existing augment and junction pass. -/

def decodeHost (cs : List Char) : Option PastContext.Host := do
  let ps ← Phonemes.readSLP? (String.mk cs)
  match ps.map Phonemes.to126 with
  | [] => none
  | p :: rest => some ⟨p,rest⟩

def sites (f : Frame) : List PastContext.Site :=
  (signs f).filterMap fun w => do
    let cs ← grade w
    let h ← decodeHost cs
    return ⟨.aorist,h,f.bare⟩

def actual : Route → PastContext.Host
  | .substitute => ⟨.p .g,[.ii]⟩
  | .retain => ⟨.p .e,[]⟩

theorem sites_eq (f : Frame) :
    sites f = [⟨.aorist,actual f.route,f.bare⟩] := by
  have one : (signs f).length = 1 := by rfl
  obtain ⟨w,hw⟩ := List.length_eq_one_iff.mp one
  have member : w ∈ signs f := by simp [hw]
  unfold sites
  rw [hw,List.filterMap_cons,grade_eq f w member]
  cases f.route <;> rfl

def mark (f : Frame) : PastContext.Mark :=
  if f.bare then .bare else if f.route = .substitute then .short else .long

def body (f : Frame) : List Phone :=
  match f.route,f.bare with
  | .substitute,false => [.p .a,.p .g,.ii]
  | .substitute,true => [.p .g,.ii]
  | .retain,false => [.p .ai]
  | .retain,true => [.p .e]

def augmented (f : Frame) := (sites f).flatMap PastContext.changes

-- connects: Panini.Certified.StemChanges | Panini.Whole.PastContext | augmented_eq | The gī onset selects aṭ, while e selects āṭ with vṛddhi. A linked māṅ suppresses both.
theorem augmented_eq (f : Frame) :
    augmented f = [(mark f,PastContext.letters (body f))] := by
  rw [augmented,sites_eq,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    PastContext.changes,PastContext.edit_eq]
  rcases f with ⟨r,n,b⟩
  cases r <;> cases b <;> rfl

def glide (p : Phone) : Sandhi.Window :=
  ⟨basic .i,.ordinary p,true,[basic .y,.ordinary p]⟩

def preverb : List Phone → List Phone
  | [] => []
  | p :: ps =>
    let edge := if Sandhi.beforeVowel Sandhi.yan (glide p) then Sound.y else .i
    .p .a :: .p .dh :: .p edge :: p :: ps

def joined (f : Frame) : List Phone :=
  [.p .a,.p .dh,.p (if f.bare && f.route == .substitute then .i else .y)] ++ body f

-- connects: Panini.Whole.PastContext | Panini.Certified.Sandhi | output_iff | Internal aṭ changes which sound immediately follows adhi. Retaining iṅ always leaves a vowel there.
theorem contact_eq (f : Frame) : preverb (body f) = joined f := by
  have ok (p : Phone) :
      Sandhi.beforeVowel Sandhi.yan (glide p) = true ↔ Sandhi.Ac (.ordinary p) := by
    rw [Sandhi.exactGlide.iff_spec,Sandhi.BeforeVowel]
    have m : Sandhi.MapsTo (glide p) Sandhi.yanRows :=
      ⟨.i,[basic .y],rfl,.head _,rfl⟩
    rw [and_iff_right (show (glide p).connected = true from rfl),and_iff_left m]
    rfl
  rcases f with ⟨r,n,b⟩
  cases r <;> cases b <;> simp only [body,preverb,ok] <;>
    first | rw [if_pos (by exact .inl (.head _))]; rfl
          | rw [if_pos (by exact .inr (.inl (by simp [Sandhi.basic])))]; rfl
          | rw [if_neg (by simp [Sandhi.Ac,Sandhi.Short,Sandhi.Long,Sandhi.basic,
                                  Sandhi.aa,Sandhi.ii,Sandhi.uu,Sandhi.rr])]; rfl

/-! ## The adjacent sic and the actual member of the third-person row. -/

def cell (n : Vacana) : AgreementEndings.Cell :=
  ⟨.lung,.atma,.prathama,Personal.number62 n⟩

def ending (n : Vacana) := (Agreement.make .atmane .prathama n).citation

theorem ending_iff (n : Vacana) (s : String) :
    AgreementEndings.assignment ⟨cell n,s⟩ ↔ s = ending n := by
  rw [← AgreementEndings.exactTing.iff_spec,AgreementEndings.test_iff]
  cases n <;> exact List.mem_singleton

def jhSite (ps : List Phone) : EndingChanges.Jh :=
  {domain := .middle,host := ps.map PastContext.code ++ ['s'],
   after := ['a'],output := ['a','t','a']}

def tail (ps : List Phone) (n : Vacana) : Option (List Phone) := do
  let s := ending n
  guard (AgreementEndings.test AgreementEndings.assign ⟨cell n,s⟩)
  match s with
  | "ta" => return [.p .t,.p .a]
  | "ātām" => return [.aa,.p .t,.aa,.p .m]
  | "jha" =>
    guard (EndingChanges.middleRun (jhSite ps))
    return [.p .a,.p .t,.p .a]
  | _ => none

def after : Vacana → List Phone
  | .eka => [.p .t,.p .a]
  | .dvi => [.aa,.p .t,.aa,.p .m]
  | .bahu => [.p .a,.p .t,.p .a]

-- connects: Panini.Certified.AgreementEndings | Panini.Certified.EndingChanges | tail_eq | Only the jha selected for the plural takes at immediately after the non-a sigmatic host.
theorem tail_eq (ps : List Phone) (n : Vacana) :
    tail ps n = some (after n) := by
  have h := (AgreementEndings.exactTing.iff_spec _).mpr ((ending_iff n _).mpr rfl)
  have k : EndingChanges.middleRun (jhSite ps) = true := by
    apply (EndingChanges.exactMiddle.iff_spec _).mpr
    exact ⟨⟨rfl,.inr (.inl rfl)⟩,⟨rfl,rfl,ps.map PastContext.code,'s',rfl,by decide⟩,rfl⟩
  simp only [tail,h,k]
  cases n <;> rfl

def sharpSite (ps ts : List Phone) : SibilantLimits.Source :=
  let l := ps.map Retroflexion.Letter.simple
  let r := ts.map Retroflexion.Letter.simple
  {site := {before := l,after := r,out := l ++ Retroflexion.lit .«ṣ» :: r},
   inAffix := true}

def sibilant (ps ts : List Phone) : Sound :=
  if SibilantLimits.suffixS (sharpSite ps ts) then .«ṣ» else .s

theorem sharp_iff (ps ts : List Phone) :
    sibilant ps ts = .«ṣ» ↔
    Retroflexion.Governs (ps.map Retroflexion.Letter.simple).reverse := by
  have a : SibilantLimits.suffixS (sharpSite ps ts) = true ↔
      Retroflexion.Governs (ps.map Retroflexion.Letter.simple).reverse := by
    rw [SibilantLimits.exactSuffixS.iff_spec]
    exact ⟨fun h => h.2.1,fun h => ⟨⟨rfl,rfl,rfl⟩,h,.inr rfl,rfl⟩⟩
  simp [sibilant,a]

theorem sharp (f : Frame) (ts : List Phone) : sibilant (joined f) ts = .«ṣ» := by
  rw [sharp_iff,← Retroflexion.governs_iff]
  rcases f with ⟨r,n,b⟩
  cases r <;> cases b <;> rfl

def soundEnd (sib : Sound) : List Phone → List Phone
  | .p .t :: rest =>
    let stop := if Consonants.runRetro ⟨.t,sib,true,.internal,false,.«ṭ»⟩ then Sound.«ṭ» else .t
    .p sib :: .p stop :: rest
  | ts => .p sib :: ts

def finalPhones : Vacana → List Phone
  | .eka => [.p .«ṣ»,.p .«ṭ»,.p .a]
  | .dvi => [.p .«ṣ»,.aa,.p .t,.aa,.p .m]
  | .bahu => [.p .«ṣ»,.p .a,.p .t,.p .a]

-- connects: Panini.Certified.SibilantLimits | Panini.Certified.Consonants | ending_eq | The actual sic s is retroflex after each of ī, ai and e. Only ta places a dental stop immediately after it.
theorem ending_eq (f : Frame) :
    soundEnd (sibilant (joined f) (after f.number)) (after f.number) =
    finalPhones f.number := by
  rw [sharp]
  have t : Consonants.runRetro ⟨.t,.«ṣ»,true,.internal,false,.«ṭ»⟩ = true := by
    apply (Consonants.exactRetroflex.iff_spec _).mpr
    refine ⟨by decide,.head _,?_,by unfold Consonants.matchesRow; decide⟩
    simp [Consonants.veto42,Consonants.veto43]
  cases f.number <;> simp only [after,soundEnd,t,if_true] <;> rfl

def render (n : Vacana) (xs : PastContext.Form) : Option String := do
  let ps ← xs.mapM fun z => match z with
    | .ordinary p => some p
    | _ => none
  let base := preverb ps
  let ts ← tail base n
  let complete := base ++ soundEnd (sibilant base ts) ts
  return Integration.Nasal.spell (complete.map Phonemes.from126)

/-- Direct criterion in IAST, independent of sign resolution, marking,
grade tests, selected augment, phoneme representation and sandhi. -/
def stem : Route → Bool → String
  | .substitute,false => "adhyagī"
  | .substitute,true => "adhigī"
  | .retain,false => "adhyai"
  | .retain,true => "adhye"

def endingText : Vacana → String
  | .eka => "ṣṭa" | .dvi => "ṣātām" | .bahu => "ṣata"

def word (f : Frame) := stem f.route f.bare ++ endingText f.number

theorem render_eq (f : Frame) :
    render f.number (PastContext.letters (body f)) = some (word f) := by
  have raw : (PastContext.letters (body f)).mapM (m := Option) (fun z => match z with
    | .ordinary p => some p
    | _ => none) = some (body f) := by
    rcases f with ⟨r,n,b⟩
    cases r <;> cases b <;> rfl
  simp only [render,raw,Option.bind_some,contact_eq,tail_eq,ending_eq]
  rcases f with ⟨r,n,b⟩
  cases r <;> cases n <;> cases b <;> rfl

def closeRun (f : Frame) : List (PastContext.Mark × String) :=
  (augmented f).filterMap fun (m,xs) => (render f.number xs).map (m,·)

theorem close_eq (f : Frame) : closeRun f = [(mark f,word f)] := by
  simp [closeRun,augmented_eq,render_eq]

def finish : Pass Frame PastContext.Mark String where
  accepts _ := True
  allows f m s := m = mark f ∧ s = word f
  run := closeRun
  checked := by intro f m s; simp [close_eq]
  progress := by intro f; exact iff_of_true trivial ⟨_,_,rfl,rfl⟩

theorem feeds : start.Feeds finish := by
  intro _ _ _ _
  exact trivial

def grammar := start.chain finish feeds

theorem trace_iff (x : Input) (r : Route) (f : Frame) (m : PastContext.Mark) (s : String) :
    ((r,f,m),s) ∈ grammar.run x ↔ Begins x r f ∧ m = mark f ∧ s = word f :=
  grammar.checked x (r,f,m) s

def Reading (x : Input) (s : String) :=
  Domain x ∧ ∃ n b, Personal.CountFits x.count n ∧ (b = true ↔ Linked x) ∧
    (s = stem .substitute b ++ endingText n ∨ s = stem .retain b ++ endingText n)

-- connects: Panini.Certified.RootChanges | Panini.Whole.PastContext | output_iff | Both and only the word forms determined by count and particle scope survive, on every licensed study aorist.
theorem output_iff (x : Input) (s : String) : s ∈ grammar.outputs x ↔ Reading x s := by
  rw [grammar.realizes]
  change (∃ p : Route × Frame × PastContext.Mark,
    Begins x p.1 p.2.1 ∧ p.2.2 = mark p.2.1 ∧ s = word p.2.1) ↔ _
  constructor
  · rintro ⟨⟨r,f,m⟩,h,_,hs⟩
    have d := ((stage_iff ..).mp h).1
    obtain ⟨_,_,_,hn,_,hb⟩ := h
    refine ⟨d,f.number,f.bare,hn,hb,?_⟩
    unfold word at hs
    cases hr : f.route <;> rw [hr] at hs
    · exact .inl hs
    · exact .inr hs
  · rintro ⟨⟨a,b,c,_⟩,n,k,hn,hk,hs|hs⟩
    · exact ⟨(.substitute,⟨.substitute,n,k⟩,mark ⟨.substitute,n,k⟩),
        ⟨a,b,c,hn,rfl,hk⟩,rfl,hs⟩
    · exact ⟨(.retain,⟨.retain,n,k⟩,mark ⟨.retain,n,k⟩),
        ⟨a,b,c,hn,rfl,hk⟩,rfl,hs⟩

theorem progress (x : Input) : Domain x ↔ grammar.run x ≠ [] :=
  grammar.productive x

theorem every_route (x : Input) (h : Domain x) (r : Route) :
    ∃ f m s, ((r,f,m),s) ∈ grammar.run x := by
  obtain ⟨f,hf⟩ := (both_start x r).mp h
  exact ⟨f,start.continues finish feeds ((begin_iff ..).mpr hf)⟩

/-- All date, event and word scans recurse on finite lists. One number
is selected, two root edits tested, and every surviving route has a
singleton continuation. There is no fuel parameter or retry. -/
theorem bounded (x : Input) : (grammar.run x).length ≤ 2 ∧
    ((grammar.run x).length = 2 ↔ Domain x) := by
  have count : (grammar.run x).length = (beginRun x).length := by
    have eq (ps : List (Route × Frame)) :
        (ps.flatMap fun (r,f) => (closeRun f).map fun (m,s) => ((r,f,m),s)).length =
        ps.length := by
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        rcases p with ⟨r,f⟩
        rw [List.flatMap_cons,List.length_append,ih]
        change ((closeRun f).map _).length + ps.length = ps.length + 1
        rw [List.length_map,close_eq,Nat.add_comm]
        rfl
    exact eq (beginRun x)
  rw [count]
  cases e : Personal.number x.count with
  | none =>
    have no : ¬Domain x := by
      intro h
      obtain ⟨n,hn⟩ := (has_number _).mp h.2.2.2
      rw [← number_iff,e] at hn
      contradiction
    simp [beginRun,e,no]
  | some n =>
    have hn := (has_number _).mpr ⟨n,(number_iff ..).mp e⟩
    by_cases ok : x.root = .iNg ∧ x.preverbs = ["adhi"] ∧ Occasion x
    · have yes (r) : offers x r = true := (offers_iff ..).mpr ok
      have d : Domain x := ⟨ok.1,ok.2.1,ok.2.2,hn⟩
      simp [beginRun,e,yes,d]
    · have no (r) : offers x r = false := Bool.eq_false_iff.mpr (mt (offers_iff ..).mp ok)
      have d : ¬Domain x := fun h => ok ⟨h.1,h.2.1,h.2.2.1⟩
      simp [beginRun,e,no,d]

/-- Neither branch collapses to the same surface spelling as its rival.
Both witnesses use the very same numerical column and māṅ evidence. -/
theorem distinct_forms (x : Input) (h : Domain x) :
    ∃ u v, u ∈ grammar.outputs x ∧ v ∈ grammar.outputs x ∧ u ≠ v := by
  obtain ⟨n,hn⟩ := (has_number _).mp h.2.2.2
  let bare := PastContext.prohibit (scene x)
  have hb : bare = true ↔ Linked x := PastContext.prohibit_iff _
  refine ⟨stem .substitute bare ++ endingText n,stem .retain bare ++ endingText n,
    (output_iff ..).mpr ⟨h,n,bare,hn,hb,.inl rfl⟩,
    (output_iff ..).mpr ⟨h,n,bare,hn,hb,.inr rfl⟩,?_⟩
  cases bare <;> cases n <;> decide

private def lesson : Input :=
  {root := .iNg,preverbs := ["adhi"],count := 1,event := 27,time := ⟨100,70,80,⟨79,some 4⟩,[]⟩}

private def old := {lesson with time := {lesson.time with first := ⟨40,some 8⟩}}
private def openEvent := {lesson with time := {lesson.time with first := ⟨80,none⟩}}

example : grammar.outputs lesson = ["adhyagīṣṭa","adhyaiṣṭa"] ∧
    grammar.outputs {lesson with count := 2} = ["adhyagīṣātām","adhyaiṣātām"] ∧
    grammar.outputs {lesson with count := 8} = ["adhyagīṣata","adhyaiṣata"] := by decide

example : grammar.outputs {lesson with root := .ik} = [] ∧
    grammar.outputs {lesson with preverbs := []} = [] ∧
    grammar.outputs {lesson with count := 0} = [] ∧
    grammar.outputs old = [] ∧ grammar.outputs openEvent = [] := by decide

example : grammar.outputs {openEvent with words := [.mang 27,.other]} =
      ["adhigīṣṭa","adhyeṣṭa"] ∧
    grammar.outputs {openEvent with words := [.mang 26,.other]} = [] ∧
    grammar.outputs {openEvent with words := [.ma,.other]} = [] := by decide

end Panini.Whole.StudyStem
