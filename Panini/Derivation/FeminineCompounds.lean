import Panini.Batch.B040
import Panini.Batch.B068
import Panini.Batch.B069
import Panini.Batch.B071
import Panini.Batch.B096
import Panini.Batch.B097
import Panini.Batch.B197
import Panini.Derivation.AgentNouns
import Panini.Derivation.Feminine

/-!
# Feminine compounds and derivatives through the direct endings

The lexical readings and contrasts follow the Kāśikā on 4.1.11–22
and 4.1.28. We use unaccented pause forms. Inputs are analysed stems,
including the sense, compound structure and the membership of lohita
in the specified part of the gaṇa. The selections are for ordinary usage.
The n-stem fragment is limited to nominatives. The short-a fragment uses
nominative and accusative. In all fragments the surface stem classes of
Feminine supply the āp and ṅī endings after marker removal. A ḍāp branch
thus inflects like ṭāp and a ṅīṣ branch like ṅīp, with their provenance
retained by B064.Route.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
-/

namespace Panini.Derivation.FeminineCompounds

open Batch Grammar
open B160 (Direct Count)
open B064 (School Route)
open B063 (Stri)

inductive NasalBase where
  | paman | siman | suparvan | sucarman
  deriving DecidableEq, Repr

def NasalBase.last : NasalBase → String
  | .paman => "pāman"
  | .siman => "sīman"
  | .suparvan => "parvan"
  | .sucarman => "carman"

def NasalBase.compound : NasalBase → Bool
  | .suparvan | .sucarman => true
  | _ => false

/-- SLP1 up to the final an. The two compounds have rv and rm
before an, preventing the additional ṅīp alternative of 4.1.28. -/
def NasalBase.pre : NasalBase → List Char
  | .paman => "pAm".data
  | .siman => "sIm".data
  | .suparvan => "suparv".data
  | .sucarman => "sucarm".data

def nRoutes (x : NasalBase) : List Route :=
  if x.compound then B064.bahu [.indeclinable] x.last false .ordinary
  else B064.nBase false x.last

-- coverage: 4.1.11 | nasal_routes | For pāman and sīman the -man prohibition excludes ṅīp.
-- coverage: 4.1.12 | nasal_routes | The su-parvan and su-carman bahuvrīhis retain the -an prohibition through the cluster check.
-- coverage: 4.1.13 | nasal_routes | Both sources give the ḍāp and unsuffixed paths in this fragment.
theorem nasal_routes (x : NasalBase) :
    nRoutes x = B064.nBase x.compound x.last ∧ nRoutes x = [.dap, .bare] ∧
    (x.compound = true → B064.clusterBlocks x.last = true) := by
  cases x <;> decide

theorem parvan_control :
    B064.nBase false "parvan" = [.ngip] ∧
    B064.bahu [.other] "rājan" false .ordinary = [.ngip,.dap,.bare] := by decide

def nEnd : Count → B151.Ending
  | .sg => .su
  | .du => .au
  | .pl => .jas

/-- B151 supplies the reversed strong form. A retained n is tested
for retroflexion before adjoining au or jas. -/
def nFinish (n : Count) (r : List Char) : Option String := do
  if n = .sg then return ← Phonemes.slpToIAST? (← AgentNouns.nEdge r)
  let 'n' :: xs := r | none
  let pre := xs.reverse
  let strong := pre ++ [B197.inPada pre]
  if n = .du then return ← Phonemes.slpToIAST? (String.mk (strong ++ B128.Sup.au.letters))
  let ['a','s'] := B128.Sup.jas.letters | none
  let form ← Phonemes.slpToIAST? (String.mk (strong ++ ['a']))
  if Visarga.atSite form true Visarga.nominal .pause = [.visarga] then return form ++ "ḥ"
  else none

def nForms (x : NasalBase) (r : Route) (n : Count) : List String :=
  let stem := x.pre ++ ['a','n']
  if r ∉ nRoutes x then []
  else if r = .dap then
    (Phonemes.slpToIAST? (String.mk (B158.ditEdit true stem))).toList.flatMap
      (fun body => Feminine.inflect body .tap .nom n)
  else (B151.nominal .ordinary (nEnd n) .lexical stem.reverse).filterMap (nFinish n)

def NasalBase.body : NasalBase → String
  | .paman => "pām"
  | .siman => "sīm"
  | .suparvan => "suparv"
  | .sucarman => "sucarm"

def bareTail (x : NasalBase) : Count → String
  | .sg => "ā"
  | .du => if x.compound then "āṇau" else "ānau"
  | .pl => if x.compound then "āṇaḥ" else "ānaḥ"

-- coverage: 4.1.13 | nasal_forms | The optional ḍāp path loses an and follows the āp paradigm, while the bare branch lengthens the penult.
-- connects: Panini.Batch.B064 | Panini.Derivation.Feminine | nasal_forms | The ḍāp options of the n-stem selection feed all three āp nominatives.
-- connects: Panini.Batch.B151 | Panini.Batch.B197 | nasal_forms | The strong n-stem retains n in dual and plural with ṇ in the two r-containing stems.
theorem nasal_forms (x : NasalBase) (n : Count) :
    nForms x .dap n = [x.body ++ Feminine.tail .tap .nom n] ∧
    nForms x .bare n = [x.body ++ bareTail x n] := by
  cases x <;> cases n <;> decide +kernel

def counts : List Count := [.sg, .du, .pl]

def recoverN (x : NasalBase) (word : String) : List (Route × Count) :=
  (nRoutes x).flatMap fun r =>
    (counts.filter fun n => word ∈ nForms x r n).map (r, ·)

theorem recoverN_iff (x : NasalBase) (r : Route) (n : Count) (w : String) :
    (r,n) ∈ recoverN x w ↔ w ∈ nForms x r n := by
  have hn : n ∈ counts := by cases n <;> decide
  simp [recoverN, hn]
  intro h
  by_cases hs : r ∈ nRoutes x
  · exact hs
  · simp [nForms, hs] at h

/-- A known member recovers the number even when suffixation is ambiguous. -/
theorem nasal_inverse (x : NasalBase) (n : Count) :
    recoverN x (x.body ++ Feminine.tail .tap .nom n) =
      (if n = .sg then [(.dap, n), (.bare, n)] else [(.dap, n)]) ∧
    recoverN x (x.body ++ bareTail x n) =
      (if n = .sg then [(.dap, n), (.bare, n)] else [(.bare, n)]) := by
  have ha (m : Count) := (nasal_forms x m).1
  have hb (m : Count) := (nasal_forms x m).2
  simp only [recoverN, (nasal_routes x).2.1, List.flatMap_cons, List.flatMap_nil,
    counts, List.filter_cons, ha, hb]
  cases x <;> cases n <;> decide +kernel


/-! ## The short-a inputs

Store the single phoneme sequence of each analysed base in SLP1.
The lexical name read by the affix selection is taken from that sequence.
This fixes, for example, the syllabification of the ai in dvaipya.
The patronymic inputs have already undergone initial strengthening.
The yañ reading from dvīpa is the non-patronymic control of the gloss.
The age readings distinguish a literal expression of first age from
old age and a posture from which the age might only be inferred. -/

inductive Entry where
  | walker (madra subordinate : Bool)
  | garga | vatsa | lohita | dvipa | kauravya | manduka
  | kumara | vrddha | uttanasaya
  deriving DecidableEq, Repr

def region (madra : Bool) := if madra then "madra" else "kuru"

def Entry.sounds : Entry → String
  | .walker m s => (if s then "bahu" else "") ++ region m ++ "cara"
  | .garga => "gArgya"
  | .vatsa => "vAtsya"
  | .lohita => "lOhitya"
  | .dvipa => "dvEpya"
  | .kauravya => "kOravya"
  | .manduka => "mARqUka"
  | .kumara => "kumAra"
  | .vrddha => "vfdDa"
  | .uttanasaya => "uttAnaSaya"

def Entry.info (stem : String) : Entry → B064.AStem
  | .walker _ _ => { stem, tit := true }
  | .garga => { stem, suffixName := "yañ", source := "garga", sense := .offspring }
  | .vatsa => { stem, suffixName := "yañ", source := "vatsa", sense := .offspring }
  | .lohita => { stem, suffixName := "yañ", source := "lohita", sense := .offspring }
  | .dvipa => { stem, suffixName := "yañ", source := "dvīpa" }
  | .kauravya => { stem, suffixName := "ṇya", sense := .offspring }
  | .manduka => { stem, suffixName := "aṇ", sense := .offspring }
  | .kumara => { stem, sense := .earlyAge }
  | .vrddha => { stem, sense := .oldAge }
  | .uttanasaya => { stem, sense := .inferredAge }

def Entry.subordinate : Entry → Bool
  | .walker _ s => s
  | _ => false

def selected (x : Entry) (sc : School) : Option Route :=
  (Phonemes.slpToIAST? x.sounds).map fun s =>
    B064.aChoice x.subordinate sc .ordinary (x.info s)

/-- ṅīp removes ya in the postconsonantal yañ cases. With ṣpha,
initial ph of the marker-free pha expands to āyan. This initial ā
preserves y. After the a of āyana drops before ṅīṣ the remaining n
undergoes the pada-internal retroflexion test. -/
def longBody (w : List Char) : Option (List Char) := do
  let base := B158.yaEdit .patronymic (.tad .longA) w
  let 'n' :: r := (B158.aiEdit .feminineI
    (base ++ B159.expandInitial ['P','a'])).reverse | none
  return r.reverse ++ [B197.inPada r.reverse]

-- coverage: 6.4.150 | y_boundary | Postconsonantal ya of these patronymics disappears before feminine ī.
-- coverage: 6.4.151 | y_boundary | The ā-initial intermediate preserves the consonant y in front of āyan.
-- coverage: 7.1.2 | y_boundary | Marker-free pha supplies āyana before the final feminine ī step.
-- connects: Panini.Batch.B158 | Panini.Batch.B159 | y_boundary | The ā-initial expansion feeds two a deletions while preserving patronymic y.
theorem y_boundary (xs : List Char) (c : Char) (hc : B158.consonant c = true) :
    let w := xs ++ [c,'y','a']
    let pre := xs ++ [c,'y','A','y','a']
    B158.yaEdit .patronymic .feminineI w = xs ++ [c] ∧
      longBody w = some (pre ++ [B197.inPada pre]) := by
  dsimp only
  refine ⟨B158.consonant_ya xs c hc _ (by decide), ?_⟩
  have hy := (B158.patronymic_boundary xs c .longA).1
  have ha := (B158.ai_loss (xs ++ [c,'y','A','y','a','n']) 'a' (by decide) .other).2.1
  simp only [longBody, hy, ne_eq, not_true_eq_false, and_false, if_false,
    show B159.expandInitial ['P','a'] = ['A','y','a','n','a'] from rfl]
  simp [List.append_assoc] at ha
  simp [ha]

def prepared (x : Entry) (r : Route) : Option (String × Stri) := do
  let w := x.sounds.data
  match r with
  | .tap => return (← Phonemes.slpToIAST? (String.mk w.dropLast), .tap)
  | .ngip =>
    let origin := if x = .garga ∨ x = .vatsa then B158.YSource.patronymic else .lexical
    return (← Phonemes.slpToIAST? (String.mk (B158.yaEdit origin .feminineI w)), .ngip)
  | .sphaNgis => return (← Phonemes.slpToIAST? (String.mk (← longBody w)), .ngip)
  | _ => none

def analysis (x : Entry) (sc : School) : Option (Route × String × Stri) := do
  let r ← selected x sc
  return (r, ← prepared x r)

def stem (x : Entry) (sc : School) : Option String :=
  (analysis x sc).map fun (_,b,s) => Feminine.stem b s

def forms (x : Entry) (sc : School) (d : Direct) (n : Count) : List String :=
  (analysis x sc).toList.flatMap fun (_,b,s) => Feminine.inflect b s d n

/-- Independent ordinary spelling and inflection class for every input. -/
def table (sc : School) : Entry → Route × String × Stri
  | .walker m true => (.tap, "bahu" ++ region m ++ "car", .tap)
  | .walker m false => (.ngip, region m ++ "car", .ngip)
  | .garga => if sc = .general then (.ngip, "gārg", .ngip)
                 else (.sphaNgis, "gārgyāyaṇ", .ngip)
  | .vatsa => if sc = .general then (.ngip, "vāts", .ngip)
                 else (.sphaNgis, "vātsyāyan", .ngip)
  | .lohita => (.sphaNgis, "lauhityāyan", .ngip)
  | .dvipa => (.tap, "dvaipy", .tap)
  | .kauravya => (.sphaNgis, "kauravyāyaṇ", .ngip)
  | .manduka => (.sphaNgis, "māṇḍūkāyan", .ngip)
  | .kumara => (.ngip, "kumār", .ngip)
  | .vrddha => (.tap, "vṛddh", .tap)
  | .uttanasaya => (.tap, "uttānaśay", .tap)

-- coverage: 4.1.16 | analysis_eq | General Garga and Vatsa patronymics take ṅīp, while the dvīpa yañ keeps y and takes ṭāp.
-- coverage: 4.1.17 | analysis_eq | The Eastern patronymics have āyaṇ or āyan before the feminine ī.
-- coverage: 4.1.18 | analysis_eq | The lohita member takes ṣpha and ṅīṣ under both schools.
-- coverage: 4.1.19 | analysis_eq | Both schools select ṣpha and ṅīṣ for the two specified patronymics.
-- coverage: 4.1.20 | analysis_eq | Only kumāra of the three age-related inputs receives ṅīp.
-- connects: Panini.Batch.B064 | Panini.Batch.B197 | analysis_eq | The selected ṣpha paths distinguish retroflex n in gārgyāyaṇī and kauravyāyaṇī from dental n elsewhere.
theorem analysis_eq (x : Entry) (sc : School) : analysis x sc = some (table sc x) := by
  cases x with
  | walker m s => cases m <;> cases s <;> cases sc <;> decide +kernel
  | _ => cases sc <;> decide +kernel

theorem stem_eq (x : Entry) (sc : School) :
    stem x sc = some ((table sc x).2.1 ++ Feminine.endingVowel (table sc x).2.2) := by
  simp [stem, analysis_eq, Feminine.stem_eq]

def surface (x : Entry) (sc : School) (d : Direct) (n : Count) :=
  (table sc x).2.1 ++ Feminine.tail (table sc x).2.2 d n

theorem forms_eq (x : Entry) (sc : School) (d : Direct) (n : Count) :
    forms x sc d n = [surface x sc d n] := by
  simp [forms, analysis_eq, Feminine.inflect_eq, surface]


/-! ## Input licensing

The following entry points retain only the derivations handled here.
For instance an iñ derivation at distance one may be grammatical while
supplying no yañ path. In the two special patronymics we likewise select
only the required ṇya and aṇ branches. -/

def walkers (m sub : Bool) (role : B040.Role) (sc : School) (d : Direct) (n : Count) :=
  if B040.select .car (region m) { role } = some .ta then forms (.walker m sub) sc d n
  else []

-- coverage: 4.1.14 | walker_forms | When the ṭa derivative is subordinate in the larger bahu compound the direct cells revert to āp.
-- coverage: 4.1.15 | walker_forms | Independent kurucara and madracara with locative ṭa give ṅīp forms in both schools.
-- connects: Panini.Batch.B040 | Panini.Batch.B064 | walker_forms | Only the locative licenses ṭa here, and subordination then determines the feminine extension.
theorem walker_forms (m sub : Bool) (role : B040.Role) (sc : School) (d : Direct) (n : Count) :
    walkers m sub role sc d n =
      (if role = .locus then
        [(if sub then "bahu" else "") ++ region m ++ "car" ++
          Feminine.tail (if sub then .tap else .ngip) d n]
      else []) := by
  have he : B040.select .car (region m) { role } = some .ta ↔ role = .locus := by
    cases m <;> cases role <;> decide
  simp only [walkers, he, forms_eq]
  cases sub <;> cases m <;> rfl

def gotra (vatsa : Bool) (depth : Nat) (sc : School) (d : Direct) (n : Count) :=
  let x := if vatsa then Entry.vatsa else .garga
  let base := (x.info "").source
  (B068.paths base { feminine := true } depth false).flatMap fun path =>
    if path = [.«yañ»] then forms x sc d n else []

-- connects: Panini.Batch.B068 | Panini.Batch.B064 | gotra_depth | The two sources reach the school-sensitive yañ analysis precisely from distance two on.
theorem gotra_depth (v : Bool) (k : Nat) (sc : School) (d : Direct) (n : Count) :
    gotra v k sc d n =
      (if 2 ≤ k then [surface (if v then .vatsa else .garga) sc d n] else []) := by
  match k with
  | 0 | 1 => cases v <;> rfl
  | k + 2 =>
    have h := B068.gargaAtDepth { feminine := true } k
    cases v <;> simp [gotra, Entry.info, h.2.1, h.2.2, forms_eq]

def named (kuru : Bool) (sc : School) (d : Direct) (n : Count) : List String :=
  if kuru then
    (B071.personal "kuru" .ordinary).flatMap fun a =>
      if a.affix = .«ṇya» then forms .kauravya sc d n else []
  else
    (B069.nameForms "maṇḍūka").flatMap fun w =>
      if Phonemes.slpToIAST? Entry.manduka.sounds = some w then forms .manduka sc d n else []

-- connects: Panini.Batch.B071 | Panini.Batch.B064 | named_forms | Kuru with ṇya, taken in the patronymic interpretation, yields kauravyāyaṇī under either school.
-- connects: Panini.Batch.B069 | Panini.Batch.B064 | named_forms | Of the three Maṇḍūka derivatives only the māṇḍūka spelling feeds this named exception.
theorem named_forms (k : Bool) (sc : School) (d : Direct) (n : Count) :
    named k sc d n = [(if k then "kauravyāyaṇ" else "māṇḍūkāyan") ++
      Feminine.tail .ngip d n] := by
  cases k
  · have h : Phonemes.slpToIAST? Entry.manduka.sounds = some "māṇḍūka" := by decide +kernel
    simp [named, B069.mandukaForms.2, h, forms_eq, surface, table]
  · simp [named, B071.kurvadiAndOccupation.1, B071.add, forms_eq, surface, table]

def readings : List (School × Direct × Count) :=
  [School.general, .eastern].flatMap fun sc =>
    [Direct.nom, .acc].flatMap fun d => counts.map (sc, d, ·)

def recover (x : Entry) (w : String) :=
  readings.filter fun (sc,d,n) => w ∈ forms x sc d n

theorem recover_iff (x : Entry) (w : String) (sc : School) (d : Direct) (n : Count) :
    (sc,d,n) ∈ recover x w ↔ w = surface x sc d n := by
  have h : (sc,d,n) ∈ readings := by cases sc <;> cases d <;> cases n <;> decide
  simp [recover, h, forms_eq]

theorem surface_iff (x : Entry) (a b : School) (d e : Direct) (n m : Count) :
    surface x a d n = surface x b e m ↔
      (a = b ∨ (x ≠ .garga ∧ x ≠ .vatsa)) ∧ n = m ∧
      (d = e ∨ n = .du ∨ ((table a x).2.2 = .tap ∧ n = .pl)) := by
  cases x with
  | walker l s => cases s <;> simp [surface, table, Feminine.cells_eq_iff]
  | garga | vatsa =>
    cases a <;> cases b <;> simp [surface, table, Feminine.cells_eq_iff] <;>
      cases d <;> cases e <;> cases n <;> cases m <;> decide +kernel
  | _ => simp [surface, table, Feminine.cells_eq_iff]

/-- With the entry known, a generated word always recovers its number.
Only Garga and Vatsa reveal the school. Case is lost in the dual, and
also in the plural for the āp stems. -/
theorem inverse (x : Entry) (a b : School) (d e : Direct) (n m : Count) :
    (b,e,m) ∈ recover x (surface x a d n) ↔
      (a = b ∨ (x ≠ .garga ∧ x ≠ .vatsa)) ∧ n = m ∧
      (d = e ∨ n = .du ∨ ((table a x).2.2 = .tap ∧ n = .pl)) := by
  rw [recover_iff, surface_iff]

theorem recovery_examples :
    recover .garga "gārgyāyaṇī" = [(.eastern,.nom,.sg)] ∧
    recover .vatsa "vātsyau" = [(.general,.nom,.du), (.general,.acc,.du)] ∧
    recover .dvipa "dvaipyāḥ" = [(.general,.nom,.pl), (.general,.acc,.pl),
      (.eastern,.nom,.pl), (.eastern,.acc,.pl)] ∧
    recover .lohita "lauhitī" = [] := by
  simp only [recover, readings, counts, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.filter_cons, forms_eq]
  decide +kernel


/-! ## What survives taddhita luk

Numbers in these paradigms count referents of the entire derivative.
The horse examples take the purchase or collective reading as given.
For bista we compute the purchase luk branch. For ācita and āḍhaka we
compute the capacity luk branch, excluding overt derivatives from this
interface. The B064 distinction between plot, length and purchase is
irrelevant for the two capacity measures. We quantify over all three
values of that auxiliary distinction and leave the sense to B097.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
-/

def dviguForms (body : String) (h : B064.DviguEnd) (u : B064.DviguUse)
    (d : Direct) (n : Count) :=
  (B064.dvigu h u).flatMap fun
    | .tap => Feminine.inflect body .tap d n
    | .ngip => Feminine.inflect body .ngip d n
    | _ => []

-- coverage: 4.1.21 | dvigu_contrast | A short-a collective outside the two length exceptions takes the ṅīp endings.
-- coverage: 4.1.22 | dvigu_contrast | With luk only an unexcepted measure shares a direct form with the collective at the same cell.
-- connects: Panini.Batch.B064 | Panini.Derivation.Feminine | dvigu_contrast | Direct realization preserves the luk distinction for nonmeasures, bista, ācita and kambalya.
theorem dvigu_contrast (body : String) (h : B064.DviguEnd) (s : B064.LukSense)
    (d : Direct) (n : Count) (hk : h ≠ .kanda) (hp : h ≠ .purusa) :
    dviguForms body h .collective d n = [body ++ Feminine.tail .ngip d n] ∧
    (dviguForms body h (.luk s) d n = dviguForms body h .collective d n ↔
      B064.isParimana h = true ∧ h ≠ .bista ∧ h ≠ .acita ∧ h ≠ .kambalya) := by
  have hlt : B064.dvigu h (.luk s) = [if h = .parimana then .ngip else .tap] := by
    cases h <;> first | contradiction | rfl
  have ht : (h = .parimana) ↔
      B064.isParimana h = true ∧ h ≠ .bista ∧ h ≠ .acita ∧ h ≠ .kambalya := by
    cases h <;> decide
  rw [← ht]
  simp only [dviguForms, hlt, (B064.collective_dvigu h).1]
  by_cases he : h = .parimana <;> simp [he, Feminine.inflect_eq, Feminine.cells_eq_iff]

def horses (ten purchase : Bool) (d : Direct) (n : Count) :=
  (VowelJunction.surfaces (if ten then "daś" else "pañc") .word false .a .a "śv").flatMap
    fun b => dviguForms b .other (if purchase then .luk .purchase else .collective) d n

-- connects: Panini.Grammar.VowelJunction | Panini.Batch.B064 | horse_readings | Pañca or daśa with aśva first contracts the two vowels and then distinguishes the purchase and group readings.
theorem horse_readings (ten purchase : Bool) (d : Direct) (n : Count) :
    horses ten purchase d n =
      [(if ten then "daśāśv" else "pañcāśv") ++ Feminine.tail
        (if purchase then .tap else .ngip) d n] := by
  have he : VowelJunction.surfaces (if ten then "daś" else "pañc") .word false .a .a "śv" =
      [if ten then "daśāśv" else "pañcāśv"] := by cases ten <;> decide +kernel
  cases purchase <;> simp [horses, he, dviguForms, B064.dvigu, B064.isParimana,
    Feminine.inflect_eq]

theorem horse_inverse (ten p q : Bool) (d e : Direct) (n m : Count) :
    horses ten p d n = horses ten q e m ↔
      p = q ∧ n = m ∧ (d = e ∨ n = .du ∨ (p = true ∧ n = .pl)) := by
  rw [horse_readings, horse_readings, List.cons.injEq, Feminine.cells_eq_iff]
  cases p <;> cases q <;> simp

def bista (tri named : Bool) (d : Direct) (n : Count) :=
  (B096.compound (.fresh (if tri then .tri else .dvi)) named .bista
    (B096.heading 37 .measure)).flatMap fun
      | none => dviguForms (if tri then "tribist" else "dvibist") .bista (.luk .purchase) d n
      | some _ => []

-- connects: Panini.Batch.B096 | Panini.Batch.B064 | bista_luk | Only the non-name luk alternative after dvi or tri feeds the bista exception.
theorem bista_luk (tri named : Bool) (d : Direct) (n : Count) :
    bista tri named d n =
      (if named then [] else [(if tri then "tribist" else "dvibist") ++ Feminine.tail .tap d n]) := by
  have he : B096.compound (.fresh (if tri then .tri else .dvi)) named .bista
      (B096.heading 37 .measure) =
      (if named then [some .thanj] else [none, some .thanj]) := by
    cases named <;> cases tri <;> decide
  cases named <;> simp [bista, he, dviguForms, B064.dvigu, B064.isParimana, Feminine.inflect_eq]

def capacityBody (tri acita : Bool) : List String :=
  VowelJunction.surfaces (if tri then "tr" else "dv") .internal false .i .aa
    (if acita then "cit" else "ḍhak")

def capacity (tri acita : Bool) (v : B097.Use) (c : B097.Vibhakti)
    (s : B064.LukSense) (d : Direct) (n : Count) :=
  (B097.derive c (.capacity v) (.dvigu (if tri then .tri else .dvi)
    (if acita then "Acita" else "AQaka"))).flatMap fun
      | .luk .WaY => (capacityBody tri acita).flatMap fun b =>
          dviguForms b (if acita then .acita else .parimana) (.luk s) d n
      | _ => []

-- connects: Panini.Batch.B097 | Panini.Batch.B064 | capacity_luk | Only the governed capacity input supplies elided ṭhañ. The two measures then select distinct feminine endings.
-- connects: Panini.Grammar.VowelJunction | Panini.Derivation.Feminine | capacity_luk | The numeral's i becomes y before the ā of the measure in every direct cell.
theorem capacity_luk (tri acita : Bool) (v : B097.Use) (c : B097.Vibhakti)
    (s : B064.LukSense) (d : Direct) (n : Count) :
    capacity tri acita v c s d n = (if c = .acc then
      [(if tri then "tryā" else "dvyā") ++ (if acita then "cit" else "ḍhak") ++
        Feminine.tail (if acita then .tap else .ngip) d n] else []) := by
  have hb : capacityBody tri acita =
      [(if tri then "tryā" else "dvyā") ++ (if acita then "cit" else "ḍhak")] := by
    cases tri <;> cases acita <;> decide +kernel
  by_cases hc : c = .acc
  · subst c
    have h := B097.dvigu_measures v (if tri then .tri else .dvi)
      (if acita then "Acita" else "AQaka") (by cases acita <;> decide)
    simp only [capacity, h, hb]
    cases acita <;> simp [dviguForms, B064.dvigu, B064.isParimana,
      Feminine.inflect_eq]
  · simp [capacity, B097.derive, B097.governed, hc]

end Panini.Derivation.FeminineCompounds
