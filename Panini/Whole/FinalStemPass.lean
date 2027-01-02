import Panini.Certified.StemEndings
import Panini.Certified.Feminines
import Panini.Certified.Schools
import Panini.Whole.MostLoss

/-!
# Surviving material at the end of 6.4

Local passes on analysed occurrences. Follow the readings and examples
in Certified.StemEndings, in particular its distinction between a veto
of 120–121 and the independent extensions, its separate y and vowel
sites, and the register of the last five citations. Inputs are SLP1
except for the technical names of marked affixes. Suffix licences,
current visible segments, bha and lexical histories come from the
analysis unless computed explicitly below. None of the passes presumes
the proposed answer of a local query. Each produces the indicated
intermediate stage only. Competing operations outside the indicated
rules, further inflection and sandhi are left open. Consonant tests
use the inventory StemEndings.cons.

* Kāśikā 6.4.120–127, 144–153, 155, 162, 164–167 and 173–175
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
* Nyāsa on grade, the two su endings and kuk
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.122.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.127.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.91.htm
-/

namespace Panini.Whole.FinalStemPass

open Certified Certified.StemEndings Batch

/-! ## Perfect contraction on arbitrary flanks

Probe 126 on the surviving copy. A positive result cancels only the
ordinary licence. In particular tṝ may contract and jṝ may do either,
even when guṇa caused the veto. The unchanged candidate is the default
when this group has no applicable contraction. -/

def shortForm (x : Perfect) := x.left ++ 'e' :: x.right
def fullForm (x : Perfect) := x.copy ++ x.left ++ x.nucleus :: x.right

def usual (x : Perfect) :=
  let s := {x with out := shortForm x}
  (perfectE s || augE s) && !inhibition {x with out := fullForm x}

def obligatory (x : Perfect) :=
  let s := {x with out := shortForm x}
  special ["tF","Pal","Baj","trap"] false false s || injury s

def variableE (x : Perfect) (out : Text) :=
  let q := {x with out}
  special ["jF","Bram","tras"] true false q || special B157.phanGroup true true q

def perfectStems (x : Perfect) : List Text :=
  if variableE x (shortForm x) then
    [shortForm x,fullForm x].filter (variableE x)
  else if obligatory x || usual x then [shortForm x]
  else [fullForm x]

def Regular (x : Perfect) :=
  BothEnvs x ∧ SimpleA x ∧ x.entry ≠ "Sas" ∧ x.entry ≠ "dad" ∧
    x.entry.toList.head? ≠ some 'v' ∧ x.fromGuna = false

def Required (x : Perfect) :=
  (BothEnvs x ∧ (x.entry = "tF" ∨ x.entry = "Pal" ∨ x.entry = "Baj" ∨
    x.entry = "trap") ∧ x.nucleus = 'a') ∨
  (x.harm ∧ BothEnvs x ∧ x.entry = "rAD" ∧ x.nucleus = 'A')

def OptionalE (x : Perfect) :=
  (BothEnvs x ∧ (x.entry = "jF" ∨ x.entry = "Bram" ∨ x.entry = "tras") ∧ x.nucleus = 'a') ∨
  (BothEnvs x ∧ (x.entry = "PaR" ∨ x.entry = "rAj" ∨ x.entry = "BrAj" ∨
    x.entry = "BrAS" ∨ x.entry = "BlAS" ∨ x.entry = "syam" ∨ x.entry = "svan") ∧
    (x.nucleus = 'a' ∨ x.nucleus = 'A'))

def PerfectReading (x : Perfect) (t : Text) :=
  ((OptionalE x ∨ Required x ∨ Regular x) ∧ t = x.left ++ ['e'] ++ x.right) ∨
  ((OptionalE x ∨ (¬ Required x ∧ ¬ Regular x)) ∧
    t = x.copy ++ (x.left ++ x.nucleus :: x.right))

theorem usual_iff (x : Perfect) : usual x ↔ Regular x := by
  have pos : (perfectE {x with out := shortForm x} || augE {x with out := shortForm x}) ↔
      BothEnvs x ∧ SimpleA x := by
    simp [exactPerfect.iff_spec,exactAugmented.iff_spec,E,shortForm,
      BothEnvs,WeakLi,SetThal,SimpleA,or_and_right]
  have neg : inhibition {x with out := fullForm x} ↔
      BothEnvs x ∧ SimpleA x ∧ (x.entry = "Sas" ∨ x.entry = "dad" ∨
        x.entry.toList.head? = some 'v' ∨ x.fromGuna) := by
    simp [exactInhibition.iff_spec,Full,fullForm,BothEnvs,WeakLi,SetThal,SimpleA]
  simp only [usual,Bool.and_eq_true,pos,Bool.not_eq_true',← Bool.not_eq_true,neg]
  rw [Regular,and_assoc]
  exact and_congr_right fun h => and_congr_right fun g => by simp [h,g]

theorem obligatory_iff (x : Perfect) : obligatory x ↔ Required x := by
  simp [obligatory,exactFour.iff_spec,exactInjury.iff_spec,Required,E,shortForm,
    BothEnvs,WeakLi,SetThal]

theorem variable_iff (x : Perfect) (t : Text) :
    variableE x t ↔ OptionalE x ∧ (t = shortForm x ∨ t = fullForm x) := by
  simp [variableE,exactThree.iff_spec,exactSeven.iff_spec,OptionalE,E,Full,
    shortForm,fullForm,BothEnvs,WeakLi,SetThal,or_and_right,and_assoc]

theorem perfect_iff (x : Perfect) (t : Text) :
    t ∈ perfectStems x ↔ PerfectReading x t := by
  by_cases o : OptionalE x
  · simp [perfectStems,variable_iff,o,PerfectReading,shortForm,fullForm]
  · by_cases h : Required x ∨ Regular x <;>
      simp [perfectStems,variable_iff,o,PerfectReading,obligatory_iff,usual_iff,
        shortForm,fullForm,← not_or,h]

private def graded : Perfect :=
  {entry := "tF",initial := 't',copy := w "ta",left := ['t'],nucleus := 'a',
   right := ['r'],fromGuna := true,out := []}
private def longA : Perfect :=
  {entry := "rAD",initial := 'r',copy := w "ra",left := ['r'],nucleus := 'A',
   right := ['D'],harm := true,markers := [],thal := true,itAug := true,out := []}

theorem perfect_controls :
    inhibition {graded with out := w "tatar"} ∧ perfectStems graded = [w "ter"] ∧
    perfectStems {graded with entry := "jF",initial := 'j',copy := w "ja",left := ['j']} =
      [w "jer",w "jajar"] ∧
    perfectStems longA = [w "reD"] ∧ perfectStems {longA with harm := false} = [w "rarAD"] ∧
    perfectStems {longA with itAug := false} = [w "rarAD"] ∧
    perfectStems {graded with entry := "trap",left := w "tr",right := ['p'],fromGuna := false} =
      [w "trep"] ∧
    perfectStems {graded with
      entry := "pac",initial := 'p',copy := w "pa",left := ['p'],right := ['c'],fromGuna := false} =
      [w "pec"] ∧
    perfectStems {graded with
      entry := "vam",initial := 'v',copy := w "va",left := ['v'],right := ['m'],fromGuna := false} =
      [w "vavam"] := by decide

/-! ## Two su occurrences

Look up the actual marked suP from case and number before editing
arvan. Return its identity beside the stem and any new it information.
The first member and the nañ analysis are independent. -/

structure HorseInput where
  previous : Text := []
  negative : Bool := false
  c : B063.Case
  n : B063.Count

def suKind (s : String) : Ending :=
  if s == "su" then .nominativeSu else if s == "sup" then .locativeSu else .other

def horseEdit (x : HorseInput) (s : String) : Text × Text :=
  let q : Nasal := ⟨x.previous,w "arvan",x.negative,suKind s,
    x.previous ++ w "arvat",['f']⟩
  if horse q then (q.out,q.newMarks) else (x.previous ++ w "arvan",[])

def horseRows (x : HorseInput) : List (String × Text × Text) :=
  let b := String.mk (x.previous ++ w "arvan")
  (Feminines.recital.eraseDups.filter fun s => Feminines.inflect ⟨.stem,b,x.c,x.n,b,s⟩).map
    fun s => (s,horseEdit x s)

def HorseReading (x : HorseInput) (s : String) (z : Text × Text) :=
  s = B063.sup x.c x.n ∧
  (((x.negative ∨ (x.c = .nom ∧ x.n = .sg)) ∧ z = (x.previous ++ w "arvan",[])) ∨
   (x.negative = false ∧ ¬(x.c = .nom ∧ x.n = .sg) ∧ z = (x.previous ++ w "arvat",['f'])))

-- connects: Panini.Certified.Feminines | Panini.Certified.StemEndings | horse_iff | The suP lookup supplies the nominative exception while locative plural sup still licenses tagged t.
theorem horse_iff (x : HorseInput) (s : String) (z : Text × Text) :
    (s,z) ∈ horseRows x ↔ HorseReading x s z := by
  have nom : suKind (B063.sup x.c x.n) = .nominativeSu ↔ x.c = .nom ∧ x.n = .sg := by
    cases x.c <;> cases x.n <;> decide
  have avail : B063.sup x.c x.n ∈ Feminines.recital.eraseDups := by
    cases x.c <;> cases x.n <;> decide
  have select : (s,z) ∈ horseRows x ↔ s = B063.sup x.c x.n ∧ z = horseEdit x s := by
    simp only [horseRows,List.mem_map,List.mem_filter,Feminines.exactSup.iff_spec,
      Feminines.isInflection,Prod.mk.injEq]
    constructor
    · rintro ⟨_,⟨_,_,_,a⟩,rfl,rfl⟩
      exact ⟨a,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨_,⟨avail,.inl rfl,trivial,rfl⟩,rfl,rfl⟩
  rw [select,HorseReading]
  apply and_congr_right
  rintro rfl
  simp only [horseEdit,exactHorse.iff_spec,ne_eq,nom]
  cases hn : x.negative <;> by_cases h : x.c = .nom ∧ x.n = .sg <;> simp [h,← not_and]

theorem horse_controls :
    horseRows ⟨[],false,.nom,.sg⟩ = [("su",w "arvan",[])] ∧
    horseRows ⟨[],false,.loc,.pl⟩ = [("sup",w "arvat",['f'])] ∧
    horseRows ⟨w "an",true,.loc,.pl⟩ = [("sup",w "anarvan",[])] := by decide

/-! ## Two edits at one boundary

Inspect the last three sounds on one snapshot. Compute the surviving
left part before joining the final reflex. This preserves the penultimate
site even when 148 removes its last vowel. The ḍha exception to 146
reads the complete stem before either edit. Scope here is y belonging
to a derived affix (base y is left for 149), with the effective onset
and suffix history supplied. In particular kya and cvi need no ī onset.
The two sides remain separate for later vowel contact. -/

structure Window where
  bha : Bool := true
  before : Text
  prior : Char
  target : Char
  final : Char
  origin : Origin
  next : Next

def Window.left (x : Window) := x.before ++ [x.prior,x.target]
def Window.ys (x : Window) : YSite :=
  {bha := x.bha,entry := "",before := x.before,prior := x.prior,target := x.target,
   rest := [x.final],origin := x.origin,following := x.next,out := x.before ++ [x.prior,x.final]}

def loseY (x : Window) := feminine x.ys || descent x.ys || extended x.ys

def LosesY (x : Window) :=
  x.bha ∧ x.target = 'y' ∧ x.prior ∈ cons ∧
  (((x.origin = .descendant ∨ x.origin = .otherTad) ∧ x.next.exposed.head? = some 'I' ∧
    x.next.tag ≠ .dualShi ∧ x.next.tag ≠ .kya ∧ x.next.tag ≠ .cvi) ∨
   (x.origin = .descendant ∧ ((x.next.taddhita ∧ x.next.exposed.head? ≠ some 'A') ∨
      x.next.tag = .kya ∨ x.next.tag = .cvi)))

theorem y_iff (x : Window) : loseY x ↔ LosesY x := by
  simp [loseY,exactTadY.iff_spec,exactDescent.iff_spec,exactExtension.iff_spec,
    Feminine,RemovedY,Window.ys,LosesY,and_assoc,or_assoc,and_or_left]

def Window.j (x : Window) (out : Text) : Junction := ⟨x.bha,x.left,x.final,x.next,out⟩

def reflex (x : Window) : Text :=
  if elideU (x.j x.left) || elideAI (x.j x.left) then []
  else if grade (x.j (x.left ++ ['o'])) then ['o']
  else [x.final]

def Grades (x : Window) := x.next.taddhita ∧ x.bha ∧ (x.final = 'u' ∨ x.final = 'U')

def Elides (x : Window) :=
  (Grades x ∧ x.next.tag = .dhaInitial ∧ x.left ++ [x.final] ≠ w "kadrU") ∨
  (((x.next.exposed.head? = some 'I' ∧ x.next.tag ≠ .dualShi) ∨ x.next.taddhita) ∧
    x.bha ∧ (x.final = 'a' ∨ x.final = 'A' ∨ x.final = 'i' ∨ x.final = 'I'))

def ReflexOf (x : Window) (r : Text) :=
  (Elides x ∧ r = []) ∨ (¬ Elides x ∧ ((Grades x ∧ r = ['o']) ∨
    (¬ Grades x ∧ r = [x.final])))

theorem reflex_iff (x : Window) (r : Text) : r = reflex x ↔ ReflexOf x r := by
  have cut : (elideU (x.j x.left) || elideAI (x.j x.left)) ↔ Elides x := by
    simp [exactDha.iff_spec,exactAI.iff_spec,Elides,Grades,Window.j,U,
      and_assoc,and_left_comm,and_comm]
  have g : grade (x.j (x.left ++ ['o'])) ↔ Grades x := by
    simp [exactGrade.iff_spec,Window.j,U,Grades]
  by_cases hc : Elides x <;> by_cases hg : Grades x <;>
    simp [reflex,ReflexOf,cut,g,hc,hg]

def junction (x : Window) :=
  let left := if loseY x then x.before ++ [x.prior] else x.left
  (left ++ reflex x,x.next.exposed)

def Joined (x : Window) (z : Text × Text) :=
  ∃ p r, ((LosesY x ∧ p = x.before ++ [x.prior]) ∨
      (¬ LosesY x ∧ p = x.before ++ [x.prior,x.target])) ∧
    ReflexOf x r ∧ z = (p ++ r,x.next.exposed)

theorem junction_iff (x : Window) (z : Text × Text) : z = junction x ↔ Joined x z := by
  by_cases h : LosesY x <;>
    simp [junction,Joined,← reflex_iff,y_iff,h,Window.left]

private def garga : Window :=
  {before := w "gAr",prior := 'g',target := 'y',final := 'a',origin := .descendant,
   next := {tag := .feminineNi,taddhita := false,exposed := ['I']}}
private def pot : Window :=
  {before := w "kamaRq",prior := 'a',target := 'l',final := 'u',origin := .base,
   next := {tag := .dhaInitial,exposed := w "eya"}}

theorem junction_controls :
    junction garga = (w "gArg",['I']) ∧
    junction {garga with origin := .otherTad} = (w "gArg",['I']) ∧
    junction {garga with origin := .otherTad,next := {exposed := w "aka"}} =
      (w "gArgy",w "aka") ∧
    junction {garga with next := {exposed := w "aka"}} = (w "gArg",w "aka") ∧
    junction {garga with next := {exposed := w "Ayana"}} = (w "gArgy",w "Ayana") ∧
    junction {garga with next := {tag := .kya,taddhita := false}} = (w "gArga",[]) ∧
    junction {garga with next := {tag := .cvi,taddhita := false}} = (w "gArga",[]) ∧
    grade (pot.j (w "kamaRqalo")) ∧ junction pot = (w "kamaRqal",w "eya") ∧
    junction {pot with before := w "ka",prior := 'd',target := 'r',final := 'U'} =
      (w "kadro",w "eya") ∧
    junction {pot with before := w "up",prior := 'a',target := 'g',next := {tag := .an,exposed := ['a']}} =
      (w "upago",['a']) ∧
    junction {pot with bha := false} = (w "kamaRqalu",w "eya") := by decide

/-! ## Kuk survives luk

Follow precisely the kuk branch of the place-name prescription 4.2.91.
The list of licensed acts computes any prior shortening or n loss.
Inside that list the bilva section excludes just naḍa and plakṣa.
The reader receives the revised stem and the fate of cha. An empty
answer means no such luk, leaving any other formation open. -/

structure PlaceInput where
  frame : Associations.Frame
  site : Schools.Place
  bha : Bool := true
  outer : Next := {tag := .an,exposed := ['a']}

def PlaceInput.key (x : PlaceInput) := x.frame.source.stem

def kukBases (x : PlaceInput) : List String :=
  (Schools.derive Schools.geo Schools.withKuk x.frame x.site).filterMap fun a =>
    match a.2.2 with
    | .kuk s "cha" => some s
    | _ => none

def Granted (x : PlaceInput) (s : String) :=
  Associations.Related x.frame (Schools.geo.row x.site) ∧ Schools.geo.meaning x.site ∧
  Schools.KukResult x.key (.kuk s "cha")

theorem kuk_iff (x : PlaceInput) (s : String) : s ∈ kukBases x ↔ Granted x s := by
  let q : Schools.Question Schools.Place :=
    ⟨x.frame,x.site,x.frame.source.token,x.key,.kuk s "cha"⟩
  have link : Schools.run Schools.geo Schools.withKuk q ↔ Granted x s := by
    simp [Schools.exactKuk.iff_spec,Schools.Law,q,Granted,PlaceInput.key]
  rw [← link,Schools.run,List.contains_iff, kukBases,List.mem_filterMap]
  constructor
  · rintro ⟨⟨i,b,a⟩,h,e⟩
    simp only at e
    split at e
    · rename_i r z
      simp only [Option.some.injEq] at e
      subst z
      change (x.frame.source.token,x.frame.source.stem,Schools.Act.kuk s "cha") ∈
        Schools.derive Schools.geo Schools.withKuk x.frame x.site
      unfold Schools.derive at h ⊢
      split at h <;> simp_all
      obtain ⟨_,m,_,_,rfl⟩ := h
      exact m
    · contradiction
  · intro h
    exact ⟨q.result,h,rfl⟩

def sectionOf (k : String) : NadaGroup :=
  if k == "naqa" then .nada else if k == "plakza" then .plaksa else .bilvaSection

def trialCha (x : PlaceInput) (s : String) : Kuk :=
  ⟨x.bha,sectionOf x.key,s.toList.dropLast,true,.cha,x.outer,s.toList,.luk⟩

def lukResults (x : PlaceInput) :=
  ((kukBases x).filter fun s => dropCha (trialCha x s)).map fun s => (s.toList,Fate.luk)

def LukReading (x : PlaceInput) (out : Text × Fate) :=
  x.bha ∧ x.outer.taddhita ∧ x.key ≠ "naqa" ∧ x.key ≠ "plakza" ∧
    ∃ s, Granted x s ∧ out = (s.toList,.luk)

private theorem final_k {x : PlaceInput} {s : String} (h : Granted x s) :
    s.toList = s.toList.dropLast ++ ['k'] := by
  rcases h.2.2 with ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩ <;>
    simp only [Schools.Act.kuk.injEq] at e <;> rw [e.1]
  · decide
  · decide
  · simp

private theorem cha_iff {x : PlaceInput} {s : String} (h : Granted x s) :
    dropCha (trialCha x s) ↔
      x.bha ∧ x.outer.taddhita ∧ x.key ≠ "naqa" ∧ x.key ≠ "plakza" := by
  have group : sectionOf x.key = .bilvaSection ↔ x.key ≠ "naqa" ∧ x.key ≠ "plakza" := by
    unfold sectionOf
    split <;> simp_all
  rw [exactCha.iff_spec]
  simp only [trialCha,group,and_true, true_and]
  rw [and_iff_left (final_k h)]
  exact and_congr_right fun _ => and_comm

-- connects: Panini.Certified.Schools | Panini.Certified.StemEndings | luk_iff | Carry the actual augmented base from the place-name grant through the bilva restriction to loss of cha.
theorem luk_iff (x : PlaceInput) (out : Text × Fate) :
    out ∈ lukResults x ↔ LukReading x out := by
  simp only [lukResults,List.mem_map,List.mem_filter,kuk_iff,LukReading]
  constructor
  · rintro ⟨s,⟨h,c⟩,rfl⟩
    obtain ⟨a,b,d,e⟩ := (cha_iff h).mp c
    exact ⟨a,b,d,e,s,h,rfl⟩
  · rintro ⟨a,b,d,e,s,h,rfl⟩
    exact ⟨s,⟨h,(cha_iff h).mpr ⟨a,b,d,e⟩⟩,rfl⟩

private def location (s : String) : PlaceInput :=
  {frame := ⟨⟨1,s,.sup 2⟩,2,[1,2],[(1,2)]⟩,site := {ground := .present}}

theorem kuk_controls :
    lukResults (location "bilva") = [(w "bilvak",.luk)] ∧
    lukResults (location "kruYcA") = [(w "kruYcak",.luk)] ∧
    lukResults (location "takzan") = [(w "takzak",.luk)] ∧
    kukBases (location "naqa") = ["naqak"] ∧ lukResults (location "naqa") = [] ∧
    lukResults {location "bilva" with site := {ground := .agent}} = [] ∧
    lukResults {location "bilva" with outer := {taddhita := false}} = [] := by decide

/-! ## Aṇ after -in and ukṣan

The first projection records the decision about the entire ṭi. On the
exceptional ukṣan route also compute the joined derivative using the
actual cut. On other routes the second projection stays empty. Thus
patronymic ukṣan still awaits the distinct loss of just a. We consider
144, 164–167 and 173 here, before separate listed derivatives. -/

structure FinalN where
  front : Text
  vowel : Char := 'i'
  sense : Meaning := .descent
  bha : Bool := true

def FinalN.base (x : FinalN) := x.front ++ [x.vowel,'n']
def FinalN.nom (x : FinalN) : Nominal :=
  {last := x.base,bha := x.bha,sense := x.sense,out := x.base}
def FinalN.cut (x : FinalN) : Junction :=
  ⟨x.bha,x.front ++ [x.vowel],'n',x.nom.following,x.front⟩

def protection (x : FinalN) :=
  nonDescent x.nom || five x.nom || (x.nom.anKeep && cluster x.nom.stem) ||
    (x.nom.anKeep && finalPair 'a' x.nom.stem)

def Protected (x : FinalN) :=
  ((∃ p, x.base = p ++ ['i','n']) ∧ x.sense ≠ .descent) ∨
  (x.base = w "gATin" ∨ x.base = w "vidaTin" ∨ x.base = w "keSin" ∨
    x.base = w "gaRin" ∨ x.base = w "paRin") ∨
  ClusterIn x.base ∨ (∃ p, x.base = p ++ ['a','n'])

theorem protection_iff (x : FinalN) : protection x ↔ x.bha ∧ Protected x := by
  have c := exactCluster.iff_spec x.nom
  have a := exactAn.iff_spec x.nom
  simp only [protection,Bool.or_eq_true,exactNonDescent.iff_spec,exactFive.iff_spec,c,a]
  simp [AnKeep,Uncut,Nominal.stem,FinalN.nom,Protected,or_assoc,and_or_left]

def exceptionForm (x : FinalN) : ExceptionForm :=
  {bha := x.bha,base := x.base,descent := x.sense == .descent,
   out := strengthen x.cut.out ++ ['a']}

def FinalN.admitted (x : FinalN) :=
  x.vowel == 'i' || (x.vowel == 'a' && x.front == w "ukz")

def InScope (x : FinalN) :=
  x.bha ∧ (x.vowel = 'i' ∨ (x.vowel = 'a' ∧ x.front = w "ukz"))

theorem active_iff (x : FinalN) :
    (x.admitted && nasalCut x.cut) ↔ InScope x := by
  simp only [FinalN.admitted,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    exactNasalCut.iff_spec,FinalN.cut,FinalN.nom,InScope]
  constructor
  · rintro ⟨h,b,_⟩
    exact ⟨b,h⟩
  · rintro ⟨b,h⟩
    refine ⟨h,b,trivial,trivial,x.vowel,['n'],by simp,?_,?_⟩
    · rcases h with e|⟨e,_⟩ <;> rw [e] <;> decide
    · simp [show 'n' ∉ vowels by decide]

def Overrides (x : FinalN) := x.base = w "ukzan" ∧ x.sense ≠ .descent

theorem ox_iff (x : FinalN) (h : InScope x) : ox (exceptionForm x) ↔ Overrides x := by
  have joined (e : x.base = w "ukzan") : (exceptionForm x).out = w "Okza" := by
    have p := congrArg (fun z : Text => z.dropLast.dropLast) e
    have front : x.front = w "ukz" := by simpa [FinalN.base] using p
    simp only [exceptionForm,FinalN.cut,front]
    decide
  rw [exactOx.iff_spec]
  by_cases e : x.base = w "ukzan"
  · have eq := joined e
    simp only [eq]
    simp [exceptionForm,e,h.1,Overrides]
  · simp [exceptionForm,e,Overrides]

abbrev Residue := Text × Option Text

def afterN (x : FinalN) : Option Residue :=
  if x.admitted && nasalCut x.cut then
    if ox (exceptionForm x) then some (x.cut.out,some (exceptionForm x).out)
    else if protection x then some (x.base,none)
    else some (x.cut.out,none)
  else none

def NReading (x : FinalN) (r : Residue) :=
  InScope x ∧ ((Overrides x ∧ r = (w "ukz",some (w "Okza"))) ∨
    (¬ Overrides x ∧ ((Protected x ∧ r = (x.base,none)) ∨
      (¬ Protected x ∧ r = (x.front,none)))))

theorem afterN_iff (x : FinalN) (r : Residue) : afterN x = some r ↔ NReading x r := by
  by_cases h : InScope x
  · by_cases e : Overrides x
    · have p := congrArg (fun z : Text => z.dropLast.dropLast) e.1
      have front : x.front = w "ukz" := by simpa [FinalN.base] using p
      have j : (exceptionForm x).out = w "Okza" :=
        (exactOx.iff_spec _ |>.mp ((ox_iff x h).mpr e)).2.2.2.2
      rw [afterN,if_pos ((active_iff x).mpr h),if_pos ((ox_iff x h).mpr e),j]
      simp only [NReading,h,e,true_and,not_true_eq_false,false_and,or_false,
        Option.some.injEq,FinalN.cut,front]
      exact eq_comm
    · rw [afterN,if_pos ((active_iff x).mpr h),if_neg (mt (ox_iff x h).mp e)]
      simp only [NReading,h,e,false_and,false_or,true_and,not_false_eq_true,protection_iff,h.1]
      have pr : protection x ↔ Protected x := by rw [protection_iff,and_iff_right h.1]
      by_cases p : Protected x
      · rw [if_pos (pr.mpr p),Option.some.injEq]
        simp only [p,true_and,not_true_eq_false,false_and,or_false]
        exact eq_comm
      · rw [if_neg (mt pr.mp p),Option.some.injEq]
        simp only [p,false_and,not_false_eq_true,true_and,false_or,FinalN.cut]
        exact eq_comm
  · rw [afterN,if_neg (mt (active_iff x).mp h)]
    simp [NReading,h]

theorem nasal_controls :
    afterN {front := w "paR"} = some (w "paRin",none) ∧
    afterN {front := w "SaNK"} = some (w "SaNKin",none) ∧
    afterN {front := w "vajr"} = some (w "vajrin",none) ∧
    afterN {front := w "bal"} = some (w "bal",none) ∧
    afterN {front := w "bal",sense := .other} = some (w "balin",none) ∧
    afterN {front := w "ukz",vowel := 'a'} = some (w "ukzan",none) ∧
    afterN {front := w "ukz",vowel := 'a',sense := .other} =
      some (w "ukz",some (w "Okza")) ∧
    afterN {front := w "paR",bha := false} = none := by
  repeat' apply And.intro
  all_goals decide

/-! ## Vowel-initial comparatives and superlatives of ṛju

Extend the ordinary ṛju treatment in MostLoss to the optional Vedic
reading. Selection follows Comparisons at 5.3.55 and 57 on a supplied
rank, standard and semantic frame. Only the vowel-initial family is
requested. As in MostLoss, the effective suffix determines bha, then
the result of the ra choice supplies the tape for BetterBase's ṭi pass.
No licence for an abstract noun in imanic is inferred here. -/

def vocalicGrants (x : Comparisons.Comparison) : List B112.Degree :=
  (if Comparisons.test (Comparisons.highest false) ⟨x,.isthan⟩ then [.isthan] else []) ++
  (if Comparisons.test Comparisons.compareWith ⟨x,.iyasun⟩ then [.iyasun] else [])

def Suits (x : Comparisons.Comparison) (d : B112.Degree) :=
  (x.frame = .unmarked ∧ d = .isthan) ∨ (Comparisons.narrower x ∧ d = .iyasun)

theorem vocalic_iff (x : Comparisons.Comparison) (d : B112.Degree) :
    d ∈ vocalicGrants x ↔ x.word = .quality ∧ x.standard < x.rank ∧ Suits x d := by
  have hi : Comparisons.test (Comparisons.highest false) ⟨x,.isthan⟩ ↔
      x.word = .quality ∧ x.standard < x.rank ∧ x.frame = .unmarked := by
    rw [Comparisons.exactNominalHighest.iff_spec]
    cases h : x.word <;> simp [Comparisons.highestNominal,h,Comparisons.nominal,Comparisons.higher]
  have cmp : Comparisons.test Comparisons.compareWith ⟨x,.iyasun⟩ ↔
      x.word = .quality ∧ x.standard < x.rank ∧ Comparisons.narrower x := by
    rw [Comparisons.exactComparative.iff_spec]
    cases h : x.word <;> simp [Comparisons.comparative,h,Comparisons.feasible,
      Comparisons.nominal,Comparisons.higher]
  by_cases w : x.word = .quality <;> by_cases r : x.standard < x.rank <;>
    simp [vocalicGrants,hi,cmp,w,r,Suits,List.mem_ite_nil_right]

def straightTrial (x : Comparisons.Comparison) (d : B112.Degree) (s : Text) : Form :=
  {bha := MostLoss.bha d,stem := w "fju",suffix := MostLoss.suffix d,
   vedic := x.register == .vedic,out := s}

def choices (x : Comparisons.Comparison) (d : B112.Degree) : List Text :=
  if x.register == .vedic then
    [w "fju",w "ra" ++ (w "fju").tail].filter fun s => straight (straightTrial x d s)
  else [w "fju"]

theorem choices_iff (x : Comparisons.Comparison) (d : B112.Degree) (h : Suits x d) (s : Text) :
    s ∈ choices x d ↔ s = w "fju" ∨ (x.register = .vedic ∧ s = w "raju") := by
  have g : Degree (straightTrial x d s) := by
    simp only [Degree,straightTrial,MostLoss.bha_iff]
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  by_cases v : x.register = .vedic
  · simp only [choices,beq_iff_eq,v,if_true,List.mem_filter,exactStraight.iff_spec,g,
      true_and,show w "ra" ++ (w "fju").tail = w "raju" by decide]
    simp [straightTrial,v]
  · simp [choices,v]

def rju (x : Comparisons.Comparison) :=
  (vocalicGrants x).flatMap fun d =>
    (choices x d).flatMap (BetterBase.normalPairs (MostLoss.grade d))

def RjuReading (x : Comparisons.Comparison) (z : BetterBase.Pieces) :=
  x.word = .quality ∧ x.standard < x.rank ∧
  ∃ d b, Suits x d ∧ (b = w "fju" ∨ (x.register = .vedic ∧ b = w "raju")) ∧
    BetterBase.Residue b z.1 ∧ z.2 = w d.material

-- connects: Panini.Certified.Comparisons | Panini.Certified.StemEndings | rju_iff | The winning degree suffix fixes bha and feeds the Vedic ra alternatives into final ṭi loss.
theorem rju_iff (x : Comparisons.Comparison) (z : BetterBase.Pieces) :
    z ∈ rju x ↔ RjuReading x z := by
  have right (d : B112.Degree) (h : Suits x d) :
      BetterBase.text (MostLoss.grade d) = w d.material := by
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl
  simp only [rju,List.mem_flatMap,vocalic_iff,BetterBase.normal_iff,BetterBase.Normal,RjuReading]
  constructor
  · rintro ⟨d,⟨q,r,f⟩,b,c,a,k⟩
    exact ⟨q,r,d,b,f,(choices_iff x d f b).mp c,a,k.trans (right d f)⟩
  · rintro ⟨q,r,d,b,f,c,a,k⟩
    exact ⟨d,⟨q,r,f⟩,b,(choices_iff x d f b).mpr c,a,k.trans (right d f).symm⟩

theorem rju_controls :
    rju ⟨.quality,4,3,.unmarked,.vedic⟩ = [(w "fj",w "izWa"),(w "raj",w "izWa")] ∧
    rju ⟨.quality,4,3,.unmarked,.ordinary⟩ = [(w "fj",w "izWa")] ∧
    rju ⟨.quality,4,3,.pair,.vedic⟩ = [(w "fj",w "Iyas"),(w "raj",w "Iyas")] ∧
    rju ⟨.quality,3,3,.unmarked,.vedic⟩ = [] := by decide

/-! ## Reading the two fixed inventories backwards

A search can include the Vedic list in addition to the ordinary list.
This is a union of sources, without a priority claim between registers.
The accent clue is optional. A clue of .regular means that there was
no local accent instruction. The proof of ambiguity below quantifies
over all spellings and clues, including those absent from both lists. -/

structure Clue where
  heard : Text
  tune : Option Accent := none
  includeVerse : Bool := false
  bha : Bool := true

abbrev Analysis := Key × Accent

def candidates (x : Clue) (keys : List Key) :=
  let tones := match x.tune with
    | some t => [t]
    | none => [Accent.regular,.initial,.final]
  keys.flatMap fun k => tones.map (k,·)

def askFixed (x : Clue) (a : Analysis) : Citation :=
  ⟨x.bha,x.includeVerse,a.1,x.heard,a.2⟩

def readBack (x : Clue) : List Analysis :=
  ((candidates x mainKeys).filter fun a => fixed false mainKeys (askFixed x a)) ++
  ((candidates x verseKeys).filter fun a => fixed true verseKeys (askFixed x a))

def Match (x : Clue) (a : Analysis) :=
  x.bha ∧ (x.tune = none ∨ x.tune = some a.2) ∧
    ((a.1,x.heard,a.2) ∈ mainReadings ∨
     (x.includeVerse ∧ (a.1,x.heard,a.2) ∈ verseReadings))

theorem candidates_iff (x : Clue) (keys : List Key) (a : Analysis) :
    a ∈ candidates x keys ↔ a.1 ∈ keys ∧ (x.tune = none ∨ x.tune = some a.2) := by
  rcases a with ⟨k,r⟩
  cases e : x.tune with
  | none => cases r <;> simp [candidates,e]
  | some t =>
    simp [candidates,e]
    constructor
    · rintro ⟨p,q,h,rfl,rfl⟩
      exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨k.1,k.2,h,rfl,rfl⟩

private theorem key_of {keys : List Key} {entries : List (Key × Realization)}
    (all : entries.map Prod.fst = keys) {k : Key} {p : Realization}
    (m : (k,p) ∈ entries) : k ∈ keys :=
  all ▸ List.mem_map.mpr ⟨(k,p),m,rfl⟩

theorem readBack_iff (x : Clue) (a : Analysis) : a ∈ readBack x ↔ Match x a := by
  simp only [readBack,List.mem_append,List.mem_filter,candidates_iff,exactCitations.iff_spec,
    exactVerse.iff_spec,askFixed,Match]
  constructor
  · rintro (⟨⟨_,t⟩,b,m⟩|⟨⟨_,t⟩,b,v,m⟩)
    · exact ⟨b,t,.inl m⟩
    · exact ⟨b,t,.inr ⟨v,m⟩⟩
  · rintro ⟨b,t,m|⟨v,m⟩⟩
    · exact .inl ⟨⟨key_of (show mainReadings.map Prod.fst = mainKeys by decide) m,t⟩,b,m⟩
    · exact .inr ⟨⟨key_of (show verseReadings.map Prod.fst = verseKeys by decide) m,t⟩,b,v,m⟩

private def inventory := mainReadings ++ verseReadings

private def compareRows (p q : Key × Realization) :=
  p.2.1 != q.2.1 || p.1 == q.1 ||
    (p.2.1 == w "EkzvAka" && p.2.2 != q.2.2)

private theorem collision {p q : Key × Realization}
    (hp : p ∈ inventory) (hq : q ∈ inventory)
    (same : p.2.1 = q.2.1) (diff : p.1 ≠ q.1) :
    p.2.1 = w "EkzvAka" ∧ p.2.2 ≠ q.2.2 := by
  have table : inventory.all (fun p => inventory.all (compareRows p)) := by decide
  have pair := List.all_eq_true.mp (List.all_eq_true.mp table p hp) q hq
  simpa [compareRows,same,diff] using pair

private theorem inInventory {x : Clue} {a : Analysis} (h : Match x a) :
    (a.1,x.heard,a.2) ∈ inventory := by
  rw [inventory,List.mem_append]
  exact h.2.2.imp id And.right

def Ambiguous (x : Clue) :=
  ∃ a ∈ readBack x, ∃ b ∈ readBack x, a.1 ≠ b.1

theorem ambiguity_iff (x : Clue) :
    Ambiguous x ↔ x.bha ∧ x.heard = w "EkzvAka" ∧ x.tune = none := by
  simp only [Ambiguous,readBack_iff]
  constructor
  · rintro ⟨a,ha,b,hb,ne⟩
    obtain ⟨word,tones⟩ := collision (inInventory ha) (inInventory hb) rfl ne
    refine ⟨ha.1,word,?_⟩
    rcases ha.2.1 with t | t
    · exact t
    rcases hb.2.1 with u | u
    · exact u
    exact (tones (Option.some.inj (t.symm.trans u))).elim
  · rintro ⟨b,s,t⟩
    exact ⟨(("ikzvAku",.anjDescent),.initial),⟨b,.inl t,.inl (by rw [s]; decide)⟩,
      (("ikzvAku",.anPlace),.final),⟨b,.inl t,.inl (by rw [s]; decide)⟩,by decide⟩

theorem citation_controls :
    readBack {heard := w "EkzvAka"} =
      [(("ikzvAku",.anjDescent),.initial),(("ikzvAku",.anPlace),.final)] ∧
    readBack {heard := w "EkzvAka",tune := some .final} =
      [(("ikzvAku",.anPlace),.final)] ∧
    readBack {heard := w "hiraRmaya"} = [(("hiraRya",.material),.regular)] ∧
    readBack {heard := w "hiraRyaya"} = [] ∧
    readBack {heard := w "hiraRyaya",includeVerse := true} =
      [(("hiraRya",.material),.regular)] := by
  repeat' apply And.intro
  all_goals decide

end Panini.Whole.FinalStemPass
