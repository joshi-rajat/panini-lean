import Panini.Certified.RecurringActs
import Panini.Certified.KrtQualifications
import Panini.Certified.ItMarkers
import Panini.Certified.LexicalChanges
import Panini.Certified.StemChanges

/-!
# When does a repeated act give a silent suffix?

Compare a finite set of special kṛt prescriptions on one analysis.
A habit or vow can yield ṇini on the same frame that offers another
derivative. Keep all such proposals apart from the explicit restrictions
of 3.2.69, 87 and 89. On ad include the competing object aṇ. On sthā
include both ka and kvip. In the named bhū branch compare kvip with
ḍu. Preserve jū of 177 and the fixed s of 21. Carry each surviving
affix through marker removal, the final nasal test of 6.4.41 and
singleton v loss under 6.1.67.

Scope is the positive rules in Grant and these three local restrictions,
before Vedic relaxation in 88 or other competition. Treat an upapada as
internal to the derivative throughout. No free niṣṭhā, general kvip,
lexical supplements, grade, tuk, contact of the resulting vowels, accent,
feminine formation or outer ending. The output preserves the marked
formation, any prescribed first-member final, the replacement at the
nasal site if present, and the suffix residue separately.

Underlying lexical identities, time, meaning and relations are as in
Certified.RecurringActs. Input adds the numeral, locus and continuity
analyses needed by 21 and 167, and the current segmented verbal edge
in SLP1 for 6.4.41. A lexical key such as jan janane is distinct from
this sound sequence. The edge is after any prior prescribed adjustment.

* Kāśikā and Padamañjarī readings beside the individual proofs in
  Panini/Certified/RecurringActs.lean and KrtQualifications.lean.
* Panini/Derivation/ZeroNouns.lean, ad_choices on the aṇ alternative.
* Panini/Derivation/PastAgents.lean and VedicNouns.lean on marker
  normalization, Instruments.lean on dental t in underlying ṣ + tran.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.41.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.67.htm
-/

namespace Panini.Whole.IterativeKrt
open Certified RecurringActs Batch
open B008 (Phone oral)

structure Input where
  f : Frame
  left : List Char
  last : Char
  numeral : Bool := false
  locus : Bool := false
  continuity : Bool := false

inductive Ending where
  | vit | an | nvin | vic | ka | kvip | nini | du | stran | tak | ta | ra
  deriving DecidableEq

def key : Ending → String
  | .vit => "viṭ" | .an => "aṇ" | .nvin => "ṇvin" | .vic => "vic"
  | .ka => "ka" | .kvip => "kvip" | .nini => "ṇini" | .du => "ḍu"
  | .stran => "ṣṭran" | .tak => "ṭak" | .ta => "ṭa" | .ra => "ra"

/-- The agency and object constraints are recovered from the same
frame as the competing viṭ. Earlier agent rules store preverbs nearest
first, the opposite order to the intervening chain. -/
def earlier (x : Input) : AgentNouns.Frame :=
  { base := .root x.f.root, word := x.f.word, vedic := vedic x.f,
    prep := x.f.intervening.reverse ++ (match x.f.u with
      | .preverb p => [p] | _ => []),
    meaning := match x.f.meaning with
      | .agent => .agent | .instrument => .instrument | _ => .other,
    link := match x.f.u with
      | .nominal _ .object _ => .object
      | .nominal _ .agent _ => .agent
      | .nominal _ .instrument _ => .means
      | .nominal _ .other _ => if x.locus then .locus else .otherSup
      | _ => .absent }

def front (f : Frame) : List Habitual.Prior :=
  f.intervening.reverse.map Habitual.Prior.upa ++
    match f.u with
    | .bare => []
    | .preverb p => [.upa p]
    | .nominal w _ _ => [.word w]

def raSite (x : Input) : Habitual.Query :=
  let ps := front x.f
  { stem := .root x.f.root, front := ps, present := x.f.time == .present,
    role := if agent x.f then .agent else .other, vedic := vedic x.f,
    readings := (if has x.f .habit then [.disposition] else []) ++
      (if has x.f .customary then [.custom] else []) ++
      (if has x.f .excellent then [.excellence] else []) ++
      (if x.continuity then [.continuity] else []),
    result := .give ((ps.map Habitual.Part.prior).reverse ++
      [.base (.root x.f.root),.krt "ra"]) }

def fixed (f : Frame) (a : Ending) : Option String :=
  if a = .ta ∧ f.word = "bhās" then some "s" else none

def lightSite (x : Input) : KrtQualifications.Light :=
  ⟨AgentNouns.attach (earlier x) "ṭa",x.numeral,fixed x.f .ta⟩

def rootKey (f : Frame) (a : Ending) :=
  if a = .kvip ∧ f.root = "ju" then "jū" else f.root

def proposed (x : Input) : Ending → Bool
  | .vit => vedicVit (attach x.f "viṭ") || eat (attach x.f "viṭ")
  | .an => x.f.root == "ad" && KrtQualifications.objectAn (AgentNouns.attach (earlier x) "aṇ")
  | .nvin => avaYaj (attach x.f "ṇvin")
  | .vic => upaYaj (attach x.f "vic")
  | .ka => stand (attach x.f "ka")
  | .kvip => stand (attach x.f "kvip") || slay (grantTrial x.f "kvip") ||
      make (grantTrial x.f "kvip") || altar (attach x.f "kvip") ||
      shine (attachAs x.f (rootKey x.f .kvip) "kvip") || surety (attach x.f "kvip")
  | .nini => habitual (attach x.f "ṇini") || vow (attach x.f "ṇini") ||
      blame (attach x.f "ṇini")
  | .du => nonName (attach x.f "ḍu")
  | .stran => nurse (attach x.f "ṣṭran") || instrument (attach x.f "ṣṭran")
  | .tak => KrtQualifications.singing (AgentNouns.attach (earlier x) "ṭak")
  | .ta => KrtQualifications.lightMaker (lightSite x)
  | .ra => KrtQualifications.raAffix (raSite x)

def Grant (x : Input) : Ending → Prop
  | .vit => VedicVitSpec (attach x.f "viṭ") ∨ EatSpec (attach x.f "viṭ")
  | .an => x.f.root = "ad" ∧ Linked x.f .object ∧ Agent x.f
  | .nvin => AvaYajSpec (attach x.f "ṇvin")
  | .vic => UpaYajSpec (attach x.f "vic")
  | .ka => StandSpec (attach x.f "ka")
  | .kvip => StandSpec (attach x.f "kvip") ∨ SlaySpec (grantTrial x.f "kvip") ∨
      MakeSpec (grantTrial x.f "kvip") ∨ AltarSpec (attach x.f "kvip") ∨
      ShineSpec (attachAs x.f (rootKey x.f .kvip) "kvip") ∨ SuretySpec (attach x.f "kvip")
  | .nini => HabitualSpec (attach x.f "ṇini") ∨ VowSpec (attach x.f "ṇini") ∨
      BlameSpec (attach x.f "ṇini")
  | .du => NonNameSpec (attach x.f "ḍu")
  | .stran => NurseSpec (attach x.f "ṣṭran") ∨ InstrumentSpec (attach x.f "ṣṭran")
  | .tak => KrtQualifications.Singing (AgentNouns.attach (earlier x) "ṭak")
  | .ta => KrtQualifications.LightMaker (lightSite x)
  | .ra => KrtQualifications.RaAffix (raSite x)

theorem object_iff (x : Input) :
    KrtQualifications.objectAn (AgentNouns.attach (earlier x) "aṇ") = true ↔
      Linked x.f .object ∧ Agent x.f := by
  have t : AgentNouns.Takes (AgentNouns.attach (earlier x) "aṇ") "aṇ" :=
    ⟨_,rfl,(AgentNouns.formation_iff ..).mpr rfl⟩
  rw [KrtQualifications.exactObjectAn.iff_spec,KrtQualifications.ObjectAn,and_iff_left t]
  have r : (earlier x).meaning = .agent ↔ Agent x.f := by
    cases e : x.f.meaning <;> simp [earlier,Agent,e]
  have l : (earlier x).link = .object ↔ Linked x.f .object := by
    cases e : x.f.u with
    | nominal _ role _ =>
      cases role <;> cases b : x.locus <;> simp [earlier,Linked,e,b]
    | _ => simp [earlier,Linked,e]
  exact and_congr l r

theorem proposed_iff (x : Input) (a : Ending) : proposed x a = true ↔ Grant x a := by
  cases a <;> simp only [proposed,Grant,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,or_assoc,object_iff,exactVedicVit.iff_spec,exactEat.iff_spec,
    exactAvaYaj.iff_spec,exactUpaYaj.iff_spec,exactStand.iff_spec,
    exactSlay.iff_spec,exactMake.iff_spec,exactAltar.iff_spec,exactShine.iff_spec,
    exactSurety.iff_spec,exactHabitual.iff_spec,exactVow.iff_spec,exactBlame.iff_spec,
    exactNonName.iff_spec,exactNurse.iff_spec,exactInstrument.iff_spec,
    KrtQualifications.exactSinging.iff_spec,KrtQualifications.exactLightMaker.iff_spec,
    KrtQualifications.exactRaAffix.iff_spec]

def barred (f : Frame) (a : Ending) :=
  rawMeat (forbid f (key a)) || slay (vetoTrial f (key a)) || make (vetoTrial f (key a))

def Barred (f : Frame) (a : Ending) :=
  RawMeatSpec (forbid f (key a)) ∨ SlaySpec (vetoTrial f (key a)) ∨
    MakeSpec (vetoTrial f (key a))

def survives (x : Input) (a : Ending) := proposed x a && !barred x.f a

theorem survives_iff (x : Input) (a : Ending) :
    survives x a = true ↔ Grant x a ∧ ¬ Barred x.f a := by
  have b : barred x.f a = true ↔ Barred x.f a := by
    simp only [barred,Barred,Bool.or_eq_true,exactRawMeat.iff_spec,exactSlay.iff_spec,
      exactMake.iff_spec,or_assoc]
  simp only [survives,Bool.and_eq_true,proposed_iff,Bool.not_eq_true',← Bool.not_eq_true,b]

/-! ## The two different losses

As in ZeroNouns, remove recitational i in the vi family before scanning.
Its common citation for 6.1.67 is still vi. In ṇini the final nasalized
vowel is present in the instruction. It protects n from final marking.
-/

def dentalN : Phone := .c (.stop .dental .nasal)
def retroN : Phone := .c (.stop .retroflex .nasal)
def retroT : Phone := .c (.stop .retroflex .voiceless)
def velarK : Phone := .c (.stop .velar .voiceless)
def dentalT : Phone := .c (.stop .dental .voiceless)

def taught : Ending → List Phone
  | .vit => [.c .v,retroT]
  | .an => [oral .a,retroN]
  | .nvin => [retroN,.c .v,dentalN]
  | .vic => [.c .v,.c (.stop .palatal .voiceless)]
  | .ka => [velarK,oral .a]
  | .kvip => [velarK,.c .v,.c (.stop .labial .voiceless)]
  | .nini => [retroN,oral .i,dentalN,.v .i .unspecified true]
  | .du => [.c (.stop .retroflex .voiced),oral .u]
  | .stran => [.c .ss,dentalT,.c .r,oral .a,dentalN]
  | .tak => [retroT,oral .a,velarK]
  | .ta => [retroT,oral .a]
  | .ra => [.c .r,oral .a]

def blocks (a : Ending) :=
  (B008.analyse (.affix false false) (taught a)).map ItMarkers.block

def audible (a : Ending) := (blocks a).flatMap ItMarkers.Block.overt

def AfterIt (a : Ending) (xs : List Phone) :=
  (a = .ra ∧ xs = [.c .r,oral .a]) ∨ ItMarkers.deletionSpec ⟨blocks a,xs⟩

theorem audible_iff (a : Ending) (xs : List Phone) : AfterIt a xs ↔ xs = audible a := by
  have d : ((blocks a).any fun b => b.overt.isEmpty) = true ↔ a ≠ .ra := by
    cases a <;> decide
  rw [AfterIt,← ItMarkers.exactDeletion.iff_spec]
  simp only [ItMarkers.erase,Bool.and_eq_true,d,decide_eq_true_eq,audible]
  by_cases h : a = .ra
  · subst a
    simp only [ne_eq,not_true_eq_false,false_and,or_false,true_and]
    rfl
  · simp [h,eq_comm]

def project : Phone → Option (B126.Phone × Char)
  | .v .a _ false => some (.p .a,'a')
  | .v .i _ false => some (.p .i,'i')
  | .v .u _ false => some (.p .u,'u')
  | .c .v => some (.p .v,'v')
  | .c .r => some (.p .r,'r')
  | .c (.stop .dental .nasal) => some (.p .n,'n')
  | .c (.stop .dental .voiceless) => some (.p .t,'t')
  | _ => none

def phones (a : Ending) := (audible a).filterMap project

theorem projected (a : Ending) : (audible a).mapM project = some (phones a) := by
  cases a <;> rfl

def viFamily : List Ending := [.vit,.nvin,.vic,.kvip]

def contact (a : Ending) : LexicalChanges.ViSite :=
  let body := (phones a).map Prod.fst
  ⟨[],.krt,if viFamily.contains a then [.p .v,.p .i] else body,body,[]⟩

def sound (a : Ending) :=
  if LexicalChanges.loseVi (contact a) then [] else audible a

def Silent (a : Ending) := a = .vit ∨ a = .nvin ∨ a = .vic ∨ a = .kvip

theorem loses_iff (a : Ending) :
    LexicalChanges.loseVi (contact a) = true ↔ Silent a := by
  rw [LexicalChanges.exactVi.iff_spec]
  cases a <;> simp only [LexicalChanges.LostVi,Silent,contact] <;> decide

def Heard (a : Ending) (ys : List Phone) :=
  ∃ xs, AfterIt a xs ∧ ((Silent a ∧ ys = []) ∨ (¬ Silent a ∧ ys = xs))

-- connects: Panini.Certified.ItMarkers | Panini.Certified.LexicalChanges | heard_iff | The residual v is removed only at the second stage. Even a singleton vowel survives.
theorem heard_iff (a : Ending) (ys : List Phone) : Heard a ys ↔ ys = sound a := by
  by_cases h : Silent a <;> simp [Heard,audible_iff,sound,loses_iff,h]

/-! ## The original suffix still distinguishes the nasal change -/

def tag : Ending → StemChanges.Tag
  | .vit => .vit | .kvip => .kvip | _ => .other

def site (x : Input) (a : Ending) : StemChanges.Final :=
  {left := x.left,last := x.last,following := {tag := tag a,sounds := (phones a).map Prod.snd},
   out := x.left ++ ['A']}

def change (x : Input) (a : Ending) : Option (List Char) :=
  if StemChanges.lastRun StemChanges.beforeVit [.longA] (site x a)
  then some (StemChanges.realizeLast (site x a) .longA) else none

def Nasal (x : Input) :=
  x.last = 'N' ∨ x.last = 'Y' ∨ x.last = 'R' ∨ x.last = 'n' ∨ x.last = 'm'

def Replacement (x : Input) (a : Ending) (v : Option (List Char)) :=
  (Nasal x ∧ a = .vit ∧ v = some (x.left ++ ['A'])) ∨
    (¬ (Nasal x ∧ a = .vit) ∧ v = none)

theorem change_iff (x : Input) (a : Ending) (v : Option (List Char)) :
    Replacement x a v ↔ v = change x a := by
  have applies : StemChanges.lastRun StemChanges.beforeVit [.longA] (site x a) = true ↔
      Nasal x ∧ a = .vit := by
    rw [StemChanges.exactVit.iff_spec]
    cases a <;> simp [StemChanges.BeforeVit,StemChanges.Nasal,Nasal,site,tag]
  have edit : StemChanges.realizeLast (site x a) .longA = x.left ++ ['A'] := by
    simp [StemChanges.realizeLast,StemChanges.Final.old,site]
  by_cases h : Nasal x ∧ a = .vit
  · rw [change,if_pos (applies.mpr h),edit]
    simp [Replacement,h.1,h.2]
  · simp only [Replacement,← and_assoc,h,false_and,false_or,not_false_eq_true,
      true_and,change,applies,if_false]

structure Result where
  parts : List Part
  firstFinal : Option String
  nasalChange : Option (List Char)
  residue : List Phone
  deriving DecidableEq

def emit (x : Input) (a : Ending) : Result :=
  ⟨build x.f (rootKey x.f a) (key a),fixed x.f a,change x a,sound a⟩

def inventory : List Ending :=
  [.vit,.an,.nvin,.vic,.ka,.kvip,.nini,.du,.stran,.tak,.ta,.ra]

def run (x : Input) := (inventory.filter (survives x)).map (emit x)

def Spelling (f : Frame) (a : Ending) (r : Result) :=
  ((a = .kvip ∧ f.root = "ju" ∧ Formation f "jū" (key a) r.parts) ∨
    (¬ (a = .kvip ∧ f.root = "ju") ∧ Formation f f.root (key a) r.parts)) ∧
  ((a = .ta ∧ f.word = "bhās" ∧ r.firstFinal = some "s") ∨
    (¬ (a = .ta ∧ f.word = "bhās") ∧ r.firstFinal = none))

def Reading (x : Input) (r : Result) : Prop :=
  ∃ a, Grant x a ∧ ¬ Barred x.f a ∧ Spelling x.f a r ∧
    Replacement x a r.nasalChange ∧ Heard a r.residue

theorem emit_iff (x : Input) (a : Ending) (r : Result) :
    emit x a = r ↔ Spelling x.f a r ∧ Replacement x a r.nasalChange ∧ Heard a r.residue := by
  rcases r with ⟨xs,s,t,v⟩
  simp only [emit,Result.mk.injEq,Spelling,formation_iff,change_iff,heard_iff,
    rootKey,fixed,← and_assoc]
  by_cases j : a = .kvip ∧ x.f.root = "ju" <;>
    by_cases b : a = .ta ∧ x.f.word = "bhās" <;> simp only [j,b,if_true,if_false,
      true_and,false_and,false_or,or_false,not_true_eq_false,not_false_eq_true] <;>
      simp [eq_comm]

-- connects: Panini.Certified.RecurringActs | Panini.Certified.KrtQualifications | run_iff | Compare the surviving proposals at one nominal and verbal occurrence, including the object aṇ veto with kravya.
-- connects: Panini.Certified.RecurringActs | Panini.Certified.StemChanges | run_iff | Keep viṭ distinct from other silent suffixes when choosing the replacement of a verbal nasal.
-- connects: Panini.Certified.StemChanges | Panini.Certified.LexicalChanges | run_iff | Both the nasal test and the singleton v loss use the same affix and the same marker-free residue.
theorem run_iff (x : Input) (r : Result) : r ∈ run x ↔ Reading x r := by
  have present (a : Ending) : a ∈ inventory := by cases a <;> decide
  simp only [run,List.mem_map,List.mem_filter,present,true_and,survives_iff,
    emit_iff,Reading,and_assoc]

/-- Reconstruct the whole result if the nasal has actually changed.
In particular a silent suffix alone would be insufficient evidence. -/
theorem nasal_iff (x : Input) (r : Result) (w : List Char) :
    r ∈ run x ∧ r.nasalChange = some w ↔
      Grant x .vit ∧ ¬ Barred x.f .vit ∧ Nasal x ∧ w = x.left ++ ['A'] ∧
      r = ⟨build x.f x.f.root "viṭ",none,some w,[]⟩ := by
  rw [run_iff]
  constructor
  · rintro ⟨⟨a,g,b,p,edit,h⟩,out⟩
    rw [out] at edit
    rcases edit with ⟨n,rfl,e⟩ | ⟨_,e⟩
    · refine ⟨g,b,n,Option.some.inj e,?_⟩
      have shape := (emit_iff x .vit r).mpr
        ⟨p,Or.inl ⟨n,rfl,out.trans e⟩,h⟩
      have replace : change x .vit = some w := by
        rw [← out,← shape]
        rfl
      rw [← shape]
      simp only [emit,replace]
      rfl
    · contradiction
  · rintro ⟨g,b,n,rfl,rfl⟩
    refine ⟨⟨.vit,g,b,?_,.inl ⟨n,rfl,rfl⟩,(heard_iff ..).mpr rfl⟩,rfl⟩
    simp [Spelling,formation_iff,key]

/-! ## Two overlapping windows -/

private theorem takes (f : Frame) (s : String) : Takes (attach f s) s :=
  ⟨_,rfl,(formation_iff ..).mpr rfl⟩

private theorem noTake (f : Frame) (s t : String) : ¬ Takes (forbid f s) t := by
  rintro ⟨_,h,_⟩
  contradiction

private theorem bar_iff (f : Frame) (s t : String) : Bars (forbid f s) t ↔ s = t := by
  simp [Bars,forbid,formation_iff,build]

/-- The anna exclusion and the kravya prohibition cut out opposite
sides of the pair. Any intervening preverbs are preserved. -/
theorem eating (x : Input) (r : x.f.root = "ad") (o : Linked x.f .object)
    (g : Agent x.f) :
    (survives x .vit = true ↔ x.f.word ≠ "anna") ∧
    (survives x .an = true ↔ x.f.word ≠ "kravya") := by
  have c : CompanionSet x.f := by
    obtain ⟨s,d,e⟩ := o
    exact .inl ⟨s,.object,d,e⟩
  have f (s : String) : (attach x.f s).f = x.f := rfl
  have u (s : String) : (forbid x.f s).f = x.f := rfl
  simp only [survives_iff,Grant,Barred,RawMeatSpec,SlaySpec,MakeSpec,Limited,Limits,
    LocalAgent,vetoTrial,VedicVitSpec,EatSpec,key,noTake,takes,f,u,bar_iff,r,o,g,c]
  simp

/-- The four-way limit applies even if the very same killing
otherwise supplies a positive ṇini grant through censure. -/
theorem censured (x : Input) (r : x.f.root = "han") (o : Linked x.f .object)
    (g : Agent x.f) (t : x.f.time = .past) (h : Feature.censureFromObject ∈ x.f.traits) :
    survives x .nini = true ↔
      x.f.word ≠ "brahman" ∧ x.f.word ≠ "bhrūṇa" ∧ x.f.word ≠ "vṛtra" := by
  have grant : Grant x .nini := .inr (.inr ⟨g,t,r,o,h,takes ..⟩)
  have u (s : String) : (forbid x.f s).f = x.f := rfl
  simp only [survives_iff,grant,Barred,RawMeatSpec,SlaySpec,MakeSpec,Limited,Limits,
    LocalAgent,vetoTrial,key,noTake,u,bar_iff,r,o,g,t]
  simp

/-! ## Checks of the complete search

The simple projections below inspect the returned list in full,
so additional unlicensed paths also fail the equalities. -/

private def obj (s : String) := B043.Companion.nominal s .object .particular

private def tails (x : Input) :=
  (run x).map fun r => (r.parts.getLast?,r.residue)

private def food (s : String) : Input :=
  {f := {root := "ad",u := obj s},left := ['a'],last := 'd'}

private def slain (s : String) : Input :=
  {f := {root := "han",u := obj s,time := .past,traits := [.censureFromObject]},
   left := ['h','a'],last := 'n'}

private def go : Input :=
  {f := {root := "gam",u := .preverb "ā",register := .mantra},left := ['g','a'],last := 'm'}

private def standBy : Input :=
  {f := {root := "sthā",u := .preverb "pra"},left := ['s','T'],last := 'A'}

theorem contrasts :
    tails (food "anna") = [(some (.krt "aṇ"),[oral .a])] ∧
    tails (food "kravya") = [(some (.krt "viṭ"),[])] ∧
    tails (food "āma") = [(some (.krt "viṭ"),[]),(some (.krt "aṇ"),[oral .a])] ∧
    tails (slain "pitṛvya") = [(some (.krt "ṇini"),[oral .i,dentalN])] ∧
    run (slain "vṛtra") = [⟨[.upapada (obj "vṛtra"),.verb "han",.krt "kvip"],none,none,[]⟩] ∧
    tails standBy = [(some (.krt "ka"),[oral .a]),(some (.krt "kvip"),[])] ∧
    run go = [⟨[.upapada (.preverb "ā"),.verb "gam",.krt "viṭ"],none,some ['g','a','A'],[]⟩] ∧
    run {go with f.register := .bhasa} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def rite (p : String) (r : B043.Register) : Input :=
  {f := {root := "yaj",u := .preverb p,register := r},left := ['y','a'],last := 'j'}

private def vowSite : Input :=
  {f := {root := "śī",u := .nominal "sthaṇḍila" .other .kind,
         traits := [.restrictedConduct,.scripturalRule]},left := ['S'],last := 'I'}

private def doing : Input :=
  {f := {root := "kṛ",u := obj "karman",time := .past},left := ['k'],last := 'f'}

theorem restrictions :
    tails (rite "ava" .mantra) = [(some (.krt "ṇvin"),[])] ∧
    run (rite "ava" .brahmana) = [] ∧
    tails (rite "upa" .brahmana) = [(some (.krt "vic"),[])] ∧
    run (rite "upa" .bhasa) = [] ∧
    tails vowSite = [(some (.krt "ṇini"),[oral .i,dentalN])] ∧
    run {vowSite with f.traits := [.habit]} = [] ∧
    tails {doing with f.traits := [.habit]} = [(some (.krt "kvip"),[])] ∧
    tails {doing with f.traits := [.habit],f.time := .present} =
      [(some (.krt "ṇini"),[oral .i,dentalN])] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def constantAct : Input :=
  {f := {root := "jas",u := .nominal "nañ" .other .particular,traits := [.customary]},
   left := ['j','a'],last := 's',continuity := true}

private def be : Input :=
  {f := {root := "bhū",u := .preverb "vi"},left := ['B'],last := 'U'}

private def nurseSite : Input :=
  {f := {root := "dheṭ",meaning := .object,time := .unspecified},left := ['D'],last := 'A'}

theorem examples :
    run {f := {root := "ju",traits := [.habit]},left := ['j'],last := 'U'} =
      [⟨[.upapada .bare,.verb "jū",.krt "kvip"],none,none,[]⟩] ∧
    run {doing with f.u := obj "bhās"} =
      [⟨[.upapada (obj "bhās"),.verb "kṛ",.krt "ṭa"],some "s",none,[oral .a]⟩] ∧
    tails {f := {root := "pā pāna",u := obj "surā"},left := ['p'],last := 'A'} =
      [(some (.krt "ṭak"),[oral .a])] ∧
    tails constantAct = [(some (.krt "ra"),[.c .r,oral .a])] ∧
    run {constantAct with continuity := false} = [] ∧
    tails be = [(some (.krt "ḍu"),[oral .u])] ∧
    tails {be with f.traits := [.name]} = [(some (.krt "kvip"),[])] ∧
    tails nurseSite = [(some (.krt "ṣṭran"),[dentalT,.c .r,oral .a])] ∧
    tails {f := {root := "yujir",meaning := .instrument},left := ['y','u'],last := 'j'} =
      [(some (.krt "ṣṭran"),[dentalT,.c .r,oral .a])] ∧
    tails {f := {root := "ci",u := obj "śyena",time := .past,meaning := .object,
                 traits := [.name,.brickPile,.forRitualFire]},left := ['c'],last := 'i'} =
      [(some (.krt "kvip"),[])] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.IterativeKrt
