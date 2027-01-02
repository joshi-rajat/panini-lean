import Panini.Certified.KrtQualifications
import Panini.Certified.VerbalAttestations
import Panini.Certified.UnadiUsage
import Panini.Whole.Unknown
import Panini.Whole.PastKrt

/-!
# Which citations can still support an inferred uṇādi analysis?

Certified.UnadiUsage assumes a curated source. Its introduction excludes
reanalysis of an ordinary derivative as an unexplained inherited name
on mere resemblance. Here that input condition is checked for a finite
set of possible ordinary explanations. Each occurrence has its own
candidate analyses supplied by the lexicographer. An independent Uṇādi
exemplification remains independent. For a residual citation keep only
inherited names, and remove the occurrence if an ordinary analysis in
the search accounts for this very stem. A matching spelling at another
root, with another preverb chain or from another occurrence cannot do so.

Include the fixed compounds of 3.2.26 and 37, past agent han with the
ordinary three objects or a Vedic extension, further ḍa, and extensions
of characteristic kvip. The extension evidence is independently
lemmatized, with the rival analyses of Certified.VerbalAttestations.
It is never manufactured from a residual citation. Assume other
ordinary explanations have already been checked, including the ordinary
jan environments and prior grants of 3.2.177. Silence of this search
does not itself prove a derivation.

Rival spellings can defeat a specific inference without establishing
a competing suffix. Supply independently known ordinary explanations
as analyses of the occurrence.

The citation uses normalized unaccented IAST. Earlier members and the
head are compared together, without a new junction operation. Lexical
keys distinguish homonyms. Birth uses SLP1 for phonemic material, so
the comparison crosses through Grammar.Phonemes as in the past kṛt
work. Only its shared sound inventory is in scope. The actual source
gloss and event determine the reading, including past versus present.
An independently sanctioned word can then be tested for a *different*
event under the direct gami provision. This projection concerns the
uṇādi inputs to 3.3.3, without restricting its other sources or its
use as a heading.

* The readings and examples beside 3.2.26, 37 in KrtQualifications,
  3.2.88, 101, 178 in VerbalAttestations, and the account of residual
  names and the three routes in Panini/Certified/UnadiUsage.lean.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.3.htm
-/

namespace Panini.Whole.ContextualGrants
open Certified RecurringActs VerbalAttestations
open UnadiUsage (Citation Analysis Event)
open Grammar

/-- The analyses listed with an occurrence are candidate readings of
its particular gloss, not a shared dictionary of potential homonyms. -/
structure Entry where
  cited : Citation
  exemplar : Bool := false
  compounds : List KrtQualifications.Source := []
  actions : List Frame := []
  derivations : List Birth.Site := []

structure Archive where
  actions : Corpus Use := {citations := []}
  births : Corpus Birth.Site := {citations := []}

def gloss (c : Citation) :=
  match c.gloss.use with
  | .traditional s | .otherName s | .description s => s

def dated (c : Citation) : RecurringActs.Time :=
  match UnadiUsage.time c.event with
  | .past => .past | .present => .present | .future => .future

def Dated (c : Citation) : RecurringActs.Time → Prop
  | .past => c.event.start + c.event.duration < c.event.now
  | .present => c.event.start ≤ c.event.now ∧ c.event.now ≤ c.event.start + c.event.duration
  | .future => c.event.now < c.event.start
  | .unspecified => False

theorem dated_iff (c : Citation) (t : RecurringActs.Time) : dated c = t ↔ Dated c t := by
  have u (a : UnadiUsage.Time) := UnadiUsage.time_iff c.event a
  cases t <;> cases e : UnadiUsage.time c.event <;>
    simp [dated,e,Dated] <;> have h := (u _).mp e <;>
    simp only [UnadiUsage.At] at h <;> omega

def fixed (c : Citation) (s : KrtQualifications.Source) :=
  c.gloss.base == ⟨s.preverbs,s.dhatu⟩ &&
    (KrtQualifications.permits KrtQualifications.fruit ⟨s,⟨"in",String.mk c.stem⟩⟩ ||
     KrtQualifications.permits KrtQualifications.three ⟨s,⟨"khaś",String.mk c.stem⟩⟩)

/-- Search the independent descriptions for any labeled result whose
entire text matches the citation. The affix is not supplied by it. -/
def Fixed (c : Citation) (s : KrtQualifications.Source) :=
  c.gloss.base = ⟨s.preverbs,s.dhatu⟩ ∧
  ∃ a, KrtQualifications.Fruit ⟨s,⟨a,String.mk c.stem⟩⟩ ∨
       KrtQualifications.Three ⟨s,⟨a,String.mk c.stem⟩⟩

theorem fixed_iff (c : Citation) (s : KrtQualifications.Source) :
    fixed c s = true ↔ Fixed c s := by
  simp only [fixed,Fixed,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    KrtQualifications.exactFruit.iff_spec,KrtQualifications.exactThree.iff_spec]
  apply and_congr_right
  intro _
  constructor
  · rintro (h | h)
    · exact ⟨"in",.inl h⟩
    · exact ⟨"khaś",.inr h⟩
  · rintro ⟨a,h | h⟩
    · have eq : a = "in" := by
        rcases h with ⟨_,_,_,⟨_,_,e⟩|⟨_,⟨_,e⟩|⟨_,e⟩|⟨_,e⟩⟩⟩ <;>
          exact congrArg KrtQualifications.Result.affix e
      subst a
      exact .inl h
    · have eq : a = "khaś" := by
        rcases h with ⟨_,⟨_,_,_,_,e⟩|⟨_,_,_,_,e⟩|⟨_,_,_,_,e⟩⟩ <;>
          exact congrArg KrtQualifications.Result.affix e
      subst a
      exact .inr h

def preverbs (f : Frame) :=
  (match f.u with | .preverb p => [p] | _ => []) ++ f.intervening

def composed (f : Frame) (w : String) := (String.join (members f ++ [w])).toList

def killer (u : Archive) (c : Citation) (f : Frame) :=
  c.stem == composed f "han" &&
    (slay (grantTrial f "kvip") || slaying ⟨attach f "kvip",gloss c,u.actions⟩)

def Killer (u : Archive) (c : Citation) (f : Frame) :=
  c.stem = composed f "han" ∧
   (SlaySpec (grantTrial f "kvip") ∨ SlayingSpec ⟨attach f "kvip",gloss c,u.actions⟩)

-- connects: Panini.Certified.RecurringActs | Panini.Certified.VerbalAttestations | killer_iff | Ordinary past han and a diagnostic Vedic extension can account for the same normalized head on different objects.
theorem killer_iff (u : Archive) (c : Citation) (f : Frame) :
    killer u c f = true ↔ Killer u c f := by
  simp only [killer,Killer,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    exactSlay.iff_spec,exactKiller.iff_spec]

def characteristicWord (u : Archive) (c : Citation) (f : Frame) :=
  (stems f).any fun z =>
    c.stem == composed f z.2 &&
    extendKvip ⟨attachAs f z.2 "kvip",gloss c,u.actions,z.1⟩

def CharacteristicWord (u : Archive) (c : Citation) (f : Frame) :=
  Characteristic f ∧ ∃ e w, Stem f e w ∧ Seen u.actions (gloss c) f w ∧
    c.stem = composed f w

private theorem takesAs (f : Frame) (w v : String) :
    TakesAs (attachAs f w "kvip") v "kvip" ↔ w = v := by
  simp [TakesAs,attachAs,formation_iff,build]

/-- Invert the proposed root of the marked attachment, so a witness
for one adjusted spelling cannot establish another. -/
theorem characteristic_iff (u : Archive) (c : Citation) (f : Frame) :
    characteristicWord u c f = true ↔ CharacteristicWord u c f := by
  have frame (w : String) : (attachAs f w "kvip").f = f := rfl
  simp only [characteristicWord,CharacteristicWord,List.any_eq_true,Prod.exists,
    stems_iff,Bool.and_eq_true,beq_iff_eq,exactCharacteristic.iff_spec,ExtendKvip,
    frame,takesAs]
  constructor
  · rintro ⟨e,w,h,r,ch,v,_,ev,rfl⟩
    exact ⟨ch,e,w,h,ev,r⟩
  · rintro ⟨ch,e,w,h,ev,r⟩
    exact ⟨e,w,h,r,ch,w,h,ev,rfl⟩

def action (u : Archive) (c : Citation) (f : Frame) :=
  c.gloss.base == ⟨preverbs f,f.root⟩ && dated c == f.time &&
    (killer u c f || characteristicWord u c f)

def Action (u : Archive) (c : Citation) (f : Frame) :=
  c.gloss.base = ⟨preverbs f,f.root⟩ ∧ Dated c f.time ∧
    (Killer u c f ∨ CharacteristicWord u c f)

theorem action_iff (u : Archive) (c : Citation) (f : Frame) :
    action u c f = true ↔ Action u c f := by
  simp only [action,Action,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    dated_iff,killer_iff,characteristic_iff,and_assoc]

/-! ## Recover a ḍa head from the independent segmented records -/

def prior (s : Birth.Site) :=
  (s.terms.filterMap Birth.Term.upasarga).mapM Phonemes.slpToIAST?

def material (s : Birth.Site) (w : String) := s.terms.map Birth.Term.text ++ [w]

def trial (u : Archive) (s : Birth.Site) (w : String) : Birth.Trial :=
  ⟨s,u.births,s.terms.map Birth.Piece.member ++ [.root s.root,.affix "ḍa"],w.toList⟩

def heads (u : Archive) := u.births.citations.filterMap fun r => r.word.getLast?

def birth (u : Archive) (c : Citation) (s : Birth.Site) :=
  c.gloss.base.root == s.root && prior s == some c.gloss.base.preverbs &&
    s.gloss == gloss c && dated c == s.time &&
    (heads u).any fun w =>
      Phonemes.slpToIAST? (String.join (material s w)) == some (String.mk c.stem) &&
        Birth.extend (trial u s w)

def BirthReading (u : Archive) (c : Citation) (s : Birth.Site) :=
  c.gloss.base.root = s.root ∧ prior s = some c.gloss.base.preverbs ∧
    s.gloss = gloss c ∧ Dated c s.time ∧ s.sense ≠ .event ∧ ¬ Birth.Ordinary s ∧
      ∃ w, Birth.Head s w.toList ∧ Evidence u.births s (material s w) ∧
        String.join (material s w) ∈ Phonemes.iastToSLP (String.mk c.stem)

private theorem head_mem (u : Archive) (s : Birth.Site) (w : String)
    (h : Evidence u.births s (material s w)) : w ∈ heads u := by
  obtain ⟨⟨r,mem,_,word⟩,_⟩ := h
  exact List.mem_filterMap.mpr ⟨r,mem,by simp [word,material]⟩

-- connects: Panini.Certified.VerbalAttestations | Panini.Grammar.Phonemes | birth_iff | Any admissible segmentation of the IAST word must have an actual shortened head with the same ordered terms in the SLP1 evidence.
theorem birth_iff (u : Archive) (c : Citation) (s : Birth.Site) :
    birth u c s = true ↔ BirthReading u c s := by
  have tested (w : String) : Birth.extend (trial u s w) = true ↔
      s.sense ≠ .event ∧ ¬ Birth.Ordinary s ∧ Birth.Head s w.toList ∧
        Evidence u.births s (material s w) := by
    rw [exactFurtherDa.iff_spec]
    simp [Birth.Extend,trial,material]
  simp only [birth,BirthReading,Bool.and_eq_true,beq_iff_eq,dated_iff,List.any_eq_true,
    tested,Phonemes.conversions_agree,and_assoc]
  constructor
  · rintro ⟨r,p,g,t,w,_,sp,a,b,h,e⟩
    exact ⟨r,p,g,t,a,b,w,h,e,sp⟩
  · rintro ⟨r,p,g,t,a,b,w,h,e,sp⟩
    exact ⟨r,p,g,t,w,head_mem u s w e,sp,a,b,h,e⟩

/-! ## Curation precedes suffix inference -/

def accounted (u : Archive) (e : Entry) :=
  e.compounds.any (fixed e.cited) || e.actions.any (action u e.cited) ||
    e.derivations.any (birth u e.cited)

def Accounted (u : Archive) (e : Entry) :=
  (∃ s ∈ e.compounds, Fixed e.cited s) ∨ (∃ f ∈ e.actions, Action u e.cited f) ∨
    ∃ s ∈ e.derivations, BirthReading u e.cited s

theorem accounted_iff (u : Archive) (e : Entry) :
    accounted u e = true ↔ Accounted u e := by
  simp only [accounted,Accounted,Bool.or_eq_true,List.any_eq_true,fixed_iff,
    action_iff,birth_iff,or_assoc]

def inherited : UnadiUsage.Use → Bool
  | .traditional _ => true
  | _ => false

def keep (u : Archive) (e : Entry) :=
  e.exemplar || (inherited e.cited.gloss.use && !accounted u e)

def Eligible (u : Archive) (e : Entry) :=
  e.exemplar = true ∨ ((∃ s, e.cited.gloss.use = .traditional s) ∧ ¬ Accounted u e)

theorem keep_iff (u : Archive) (e : Entry) : keep u e = true ↔ Eligible u e := by
  have h (k : UnadiUsage.Use) : inherited k = true ↔ ∃ s, k = .traditional s := by
    cases k <;> simp [inherited]
  simp only [keep,Eligible,Bool.or_eq_true,Bool.and_eq_true,h,
    Bool.not_eq_true',← Bool.not_eq_true,accounted_iff]

structure Search where
  sources : UnadiUsage.Sources
  archive : Archive
  entries : List Entry
  context : UnadiUsage.Context
  event : Event

def usable (x : Search) := (x.entries.filter (keep x.archive)).map Entry.cited

theorem usable_iff (x : Search) (c : Citation) :
    c ∈ usable x ↔ ∃ e ∈ x.entries, Eligible x.archive e ∧ e.cited = c := by
  simp only [usable,List.mem_map,List.mem_filter,keep_iff,and_assoc]

/-- Generate possibilities from every supplied split, without assuming
the boundary fits, the gloss matches, the row is admissible, or the
route is already justified. Equal analyses need only be tested once. -/
def reconstruct (x : Search) (c : Citation) (r : UnadiUsage.Route) : Analysis :=
  ⟨x.context.base,String.mk (c.stem.take c.boundary),
   ⟨String.mk (c.stem.drop c.boundary),c.evidence.map UnadiUsage.marker⟩,
   r,.suffix,UnadiUsage.time x.event⟩

def routes : List UnadiUsage.Route := [.taught,.newBase,.newAffix]

def possible (x : Search) :=
  Unknown.unique (x.entries.flatMap fun e => routes.map (reconstruct x e.cited))

def question (x : Search) (a : Analysis) : UnadiUsage.Query :=
  ⟨x.sources,usable x,x.context,x.event,a⟩

def run (x : Search) :=
  (possible x).filter fun a =>
    UnadiUsage.presentUse (question x a) || UnadiUsage.pastUse (question x a)

/-- Go backwards from a proposed analysis to an admissible occurrence.
Attested requires recomposition of the entire observed word, the exact
marker evidence and an independently valid route through the lessons. -/
def EvidenceAt (x : Search) (a : Analysis) (t : UnadiUsage.Time) :=
  UnadiUsage.At x.event t ∧ ∃ e ∈ x.entries, Eligible x.archive e ∧
    UnadiUsage.Attested x.sources x.context t e.cited a

def Reading (x : Search) (a : Analysis) :=
  (((∃ s, x.context.use = .traditional s) ∨ (∃ s, x.context.use = .otherName s)) ∧
    EvidenceAt x a .present) ∨ EvidenceAt x a .past

theorem supported_iff (x : Search) (a : Analysis) (t : UnadiUsage.Time) :
    UnadiUsage.Supported (question x a) t ↔ EvidenceAt x a t := by
  unfold UnadiUsage.Supported EvidenceAt
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨c,m,h⟩
    obtain ⟨e,mem,k,rfl⟩ := (usable_iff x c).mp m
    exact ⟨e,mem,k,h⟩
  · rintro ⟨e,mem,k,h⟩
    exact ⟨e.cited,(usable_iff ..).mpr ⟨e,mem,k,rfl⟩,h⟩

theorem recovered {x : Search} {a : Analysis} {t : UnadiUsage.Time}
    (h : EvidenceAt x a t) : a ∈ possible x := by
  obtain ⟨time,e,m,_,_,_,stem,bound,markers,_,base,bearer,sense⟩ := h
  have route : a.route ∈ routes := by cases a.route <;> decide
  rw [possible,Unknown.mem_unique,List.mem_flatMap]
  refine ⟨e,m,List.mem_map.mpr ⟨a.route,route,?_⟩⟩
  simp only [reconstruct,stem,bound,List.take_left,List.drop_left,
    (UnadiUsage.time_iff ..).mpr time,← markers,← base,← bearer,← sense]
  rfl

-- connects: Panini.Certified.KrtQualifications | Panini.Certified.UnadiUsage | run_iff | Entire stipulated in and khaś stems screen residual occurrences before inference of a suffix or a new base.
-- connects: Panini.Certified.VerbalAttestations | Panini.Certified.UnadiUsage | run_iff | A diagnostic ordinary explanation removes its own occurrence from the residual evidence for the time and use under consideration.
theorem run_iff (x : Search) (a : Analysis) : a ∈ run x ↔ Reading x a := by
  simp only [run,List.mem_filter,Bool.or_eq_true,UnadiUsage.exactPresent.iff_spec,
    UnadiUsage.exactPast.iff_spec,UnadiUsage.PresentSpec,UnadiUsage.PastSpec,
    supported_iff,Reading]
  apply and_iff_right_of_imp
  rintro (⟨_,h⟩ | h) <;> exact recovered h

/-- Carry the identified base, its particular allomorph and the full
suffix into the lexical series. The original analysis retains its own time sense. -/
def word (a : Analysis) : UnadiUsage.Word := ⟨a.base,a.left,a.krt,.unadi⟩

def forward (x : Search) (lex : List UnadiUsage.Series) (later : Event) :=
  (run x).flatMap fun a =>
    (UnadiUsage.futureEffect (.direct lex (word a) later)).toList.map fun out => (a,out)

theorem future_iff (x : Search) (lex : List UnadiUsage.Series) (later : Event)
    (a : Analysis) (out : UnadiUsage.Outcome) :
    (a,out) ∈ forward x lex later ↔
      Reading x a ∧ later.now < later.start ∧ UnadiUsage.Member lex (word a) ∧
        out = .construe (word a) .suffix .future := by
  have step : UnadiUsage.futureEffect (.direct lex (word a) later) = some out ↔
      later.now < later.start ∧ UnadiUsage.Member lex (word a) ∧
        out = .construe (word a) .suffix .future := by
    rw [← beq_iff_eq]
    exact UnadiUsage.exactFuture.iff_spec (.direct lex (word a) later,out)
  simp only [forward,List.mem_flatMap,List.mem_map,Option.mem_toList,Prod.mk.injEq]
  rw [← step,← run_iff]
  constructor
  · rintro ⟨b,m,o,h,rfl,rfl⟩
    exact ⟨m,h⟩
  · exact fun ⟨m,h⟩ => ⟨a,m,out,h,rfl,rfl⟩

theorem distinct (x : Search) : (run x).Nodup :=
  List.Pairwise.filter _ (Unknown.nodup _)

/-- The only support for a recovered analysis cannot be a residual
entry with an ordinary explanation. This applies independently of the
availability of a universal lesson or a matching allomorph. -/
theorem screened (x : Search)
    (h : ∀ e ∈ x.entries, e.exemplar = false ∧ Accounted x.archive e) : run x = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro a m
  have no (t : UnadiUsage.Time) : ¬ EvidenceAt x a t := by
    rintro ⟨_,e,mem,k,_⟩
    obtain ⟨res,known⟩ := h e mem
    rcases k with yes | ⟨_,free⟩
    · exact Bool.false_ne_true (res.symm.trans yes)
    · exact free known
  rcases (run_iff ..).mp m with ⟨_,present⟩ | past
  · exact no _ present
  · exact no _ past

/-! ## Occurrence controls

Use the ordinary analyses from the cited modules. The competing
boundary in the fruit example is a synthetic adversarial split. A
recognized left side would otherwise permit a new-affix inference.
No additional Uṇādi etymology is asserted for these controls.
-/

private def present : Event := ⟨1,2,2⟩
private def past : Event := ⟨0,1,2⟩
private def later : Event := ⟨25,1,1⟩

private def sample (root sense w : String) (n : Nat) (time : Event)
    (pre : List String := []) (ds : List UnadiUsage.Diagnostic := []) : Citation :=
  ⟨⟨⟨pre,root⟩,.traditional sense⟩,time,w.toList,n,ds⟩

private def fruit : Entry :=
  {cited := sample "grah" "fruit" "phalegrahi" 9 present,
   compounds := [{dhatu := "grah",word := "phala"}]}

private def path : Entry :=
  {cited := sample "dhmā" "path" "pāṇindhama" 9 present,
   compounds := [{dhatu := "dhmā",word := "pāṇi",role := .locus}]}

private def spurious : Search :=
  ⟨⟨[],[(fruit.cited.gloss.base,"phalegrah")]⟩,{},[fruit],fruit.cited.gloss,present⟩

theorem fixedControls :
    accounted {} fruit = true ∧ accounted {} path = true ∧
    accounted {} {path with compounds := [{dhatu := "dhmā",word := "pāṇi"}]} = false ∧
    accounted {} {fruit with cited.stem := "phalagrahi".toList} = false ∧
    UnadiUsage.presentUse
      {question spurious (reconstruct spurious fruit.cited .newAffix) with
       citations := [fruit.cited]} = true ∧
    run spurious = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private def parent : Frame :=
  {root := "han",last := "n",register := .brahmana,time := .past,
   u := .nominal "mātṛ" .object .particular}

private def moving : Frame := {root := "gam",traits := [.customary]}
private def killing : Entry :=
  {cited := sample "han" "slew" "mātṛhan" 7 past,actions := [parent]}
private def mobile : Entry :=
  {cited := sample "gam" "go" "jagat" 5 present,actions := [moving]}
private def observed : Archive :=
  {actions := {citations := [⟨⟨parent,"slew"⟩,["mātṛ","han"]⟩,
      ⟨⟨parent,"slew"⟩,["mātṛ","ghāta"]⟩,⟨⟨moving,"go"⟩,["jagat"]⟩]}}

theorem witnessControls :
    accounted observed killing = true ∧ accounted {} killing = false ∧
    accounted observed {killing with cited.event := present} = false ∧
    accounted observed mobile = true ∧
    accounted observed {mobile with cited.stem := "gam".toList} = false ∧
    accounted {observed with actions.rivals := [⟨⟨moving,"go"⟩,["jagat"]⟩]} mobile = false ∧
    keep observed {mobile with exemplar := true} = true := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def ditch : Birth.Site :=
  {root := "khan",body := "Kan",terms := [.preverb "pari"],sense := .object,
   gloss := "what was dug around"}

private def moat : Entry :=
  {cited := sample "khan" ditch.gloss "parikha" 6 past ["pari"],derivations := [ditch]}

private def recorded : Archive :=
  {births := {citations := [⟨ditch,["pari","Ka"]⟩]}}

theorem headControls :
    accounted recorded moat = true ∧
    accounted recorded {moat with cited.stem := "parikhā".toList} = false ∧
    accounted {births := {citations := [⟨ditch,["pari","Kana"]⟩]}} moat = false ∧
    accounted recorded {moat with cited.gloss.base.preverbs := ["pra"]} = false := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-! ## The three routes and a second temporal construal

Use the caṭula, ṛphiḍa and vartman examples in UnadiUsage. The gamin
fixture supplies an independent ini citation and lesson for the earlier
analysis as a test input. The future word is from the quoted series.
-/

private def ini : UnadiUsage.Suffix := ⟨"in",['i']⟩
private def manin : UnadiUsage.Suffix := ⟨"man",['i','n']⟩
private def ulac : UnadiUsage.Suffix := ⟨"ula",['c']⟩

private def lessons : UnadiUsage.Sources :=
  ⟨[⟨.specified [⟨[],"gam"⟩],ini⟩,⟨.allRoots,manin⟩,⟨.specified [⟨[],"hṛṣ"⟩],ulac⟩],
    [(⟨[],"ṛ"⟩,"ṛ")]⟩

private def lookup (c : Citation) (isExample : Bool := false) : Search :=
  ⟨lessons,{},[{cited := c,exemplar := isExample}],c.gloss,c.event⟩

private def catula := lookup (sample "caṭ" "caṭula" "caṭula" 3 present [] [.identified 'c'])
private def inferred := lookup (sample "ṛ" "ṛphiḍa" "ṛphiḍa" 1 present [] [.blockedGuna])
private def road := lookup (sample "vṛt" "vartman" "vartman" 4 past []
  [.identified 'i',.identified 'n']) true

theorem routesChecked :
    run catula = [⟨⟨[],"caṭ"⟩,"caṭ",ulac,.newBase,.suffix,.present⟩] ∧
    run inferred = [⟨⟨[],"ṛ"⟩,"ṛ",⟨"phiḍa",['k']⟩,.newAffix,.suffix,.present⟩] ∧
    run road = [⟨⟨[],"vṛt"⟩,"vart",manin,.taught,.suffix,.past⟩] ∧
    run {road with event := present} = [] ∧
    run {inferred with sources.bases := []} = [] ∧
    forward road [] later = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private def going :=
  lookup (sample "gam" "goer" "gamin" 3 present [] [.identified 'i']) true

private def analysis : Analysis := ⟨⟨[],"gam"⟩,"gam",ini,.taught,.suffix,.present⟩

theorem twoEvents :
    run {going with entries := going.entries ++ going.entries} = [analysis] ∧
    forward going [] later =
      [(analysis,.construe ⟨⟨[],"gam"⟩,"gam",ini,.unadi⟩ .suffix .future)] ∧
    forward going [] present = [] ∧
    forward {going with entries := []} [] later = [] ∧
    forward {going with event := later} [] later = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.ContextualGrants
