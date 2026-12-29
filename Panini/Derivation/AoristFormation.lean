import Panini.Batch.B031
import Panini.Batch.B034
import Panini.Batch.B062
import Panini.Batch.B125
import Panini.Batch.B154
import Panini.Batch.B155
import Panini.Batch.B165
import Panini.Batch.B174
import Panini.Batch.B186
import Panini.Batch.B187
import Panini.Batch.B194
import Panini.Batch.B200
import Panini.Grammar.VowelJunction
import Panini.Derivation.Reduplication

/-!
# When do three aorists imply three replacements of cli?

The ordinary sample is kartari, third singular, without a preverb in the
calculated word. We take the analysis of the root and the two senses of
śliṣ as inputs. For śliṣ we expose the verb inside the cited constructions
before adding ā or sam + ā. For duh the input also specifies whether the
fruit of the action accrues to the agent, here selecting the middle. Other
entries are restricted to the active reading. Dheṭ 'drink' has prepared
ā in place of e. Śvi takes iṭ before sic, while duh, lih, dah and dṛś do
not. We assume these lexical facts. No passive or impersonal derivation,
accent, external sandhi or optional consonant doubling is attempted.

The Kāśikā and Nyāsa examples and the Bālamanoramā on 7.4.18 determine
the readings. For the copy of śvi we use short i as printed at 3.1.49,
rather than the long spelling on the linked page for 3.1.58.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.43.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.44.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.45.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.46.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.47.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.48.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.52.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.55.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.57.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.58.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.73.htm
-/

namespace Panini.Derivation.AoristFormation

open Batch Grammar
open Grammar.Visarga (iast)
open Reduplication (consonant slp inputCopy)

inductive Reading where
  | duh (forSelf : Bool)
  | lih | dah
  | slis (sense : B034.Contact)
  | drs | sri | dru | sru | dhet | svi | vac
  deriving Repr, DecidableEq

def block : Reading → B123.Block
  | .duh _ => ⟨[.d], .u, [.h]⟩
  | .lih => ⟨[.l], .i, [.h]⟩
  | .dah => ⟨[.d], .a, [.h]⟩
  | .slis _ => ⟨[.sh,.l], .i, [.ss]⟩
  | .drs => ⟨[.d], .rv, [.sh]⟩
  | .sri => ⟨[.sh,.r], .i, []⟩
  | .dru => ⟨[.d,.r], .u, []⟩
  | .sru => ⟨[.s,.r], .u, []⟩
  | .dhet => ⟨[.dh], .aa, []⟩
  | .svi => ⟨[.sh,.v], .i, []⟩
  | .vac => B123.vac

def stem (r : Reading) : B034.Stem :=
  match r with
  | .duh _ | .lih | .dah =>
    let b := block r
    let nucleus : Sound := match b.vowel with | .u => .u | .i => .i | _ => .a
    .plain (b.onset.map consonant ++ [nucleus] ++ b.coda.map consonant) false
  | .slis sense => .slis sense
  | .drs => .drs | .sri => .sri | .dru => .dru | .sru => .sru
  | .dhet => .dhet | .svi => .svi | .vac => .vac

def ending : Reading → B034.Ending
  | .duh true => .ta
  | _ => .tip

def personal (e : B034.Ending) : String :=
  match B062.secondary (if e.parasmai then .para else .atma) .prathama .sg with
  | [.t] => "t"
  | [.t,.a] => "ta"
  | _ => ""

inductive Path where
  | ang | cang | ksa | ksaLuk | sic | sicLuk
  deriving Repr, DecidableEq

def Path.original : Path → B034.Substitute
  | .ang => .ang | .cang => .cang
  | .ksa | .ksaLuk => .ksa
  | .sic | .sicLuk => .sic

def paths (a : B034.Substitute) (r : Reading) (e : B034.Ending) : List Path :=
  match a with
  | .ang => [.ang] | .cang => [.cang]
  | .ksa =>
    let p := if e.parasmai then B174.Pada.parasmai else .atmane
    (B174.ksa (String.mk (slp (block r))) ⟨p, personal e⟩).map
      fun x => if x.isEmpty then .ksaLuk else .ksa
  | .sic =>
    if r = .dhet then
      let p := if e.parasmai then B031.Pada.parasmai else .atmane
      (B031.sic .dhet ⟨p,.third,.sg⟩).map fun x => if x = .luk then .sicLuk else .sic
    else [.sic]
  | .cin => []

def plans (r : Reading) (l : B034.Lakara) : List Path :=
  (B034.derive (stem r) .ordinary l (ending r)).flatMap fun f =>
    paths f.infixSlot r f.ending

-- coverage: 3.1.43 | plan_exact | Every surviving path requires luṅ, including those on which the chosen replacement is subsequently lost.
-- connects: Panini.Batch.B034 | Panini.Batch.B174 | plan_exact | Feed the frame's own pada and personal ending to the ksa test.
-- connects: Panini.Batch.B034 | Panini.Batch.B031 | plan_exact | Only after cli replacement can optional sic loss refine the frame.
theorem plan_exact (r : Reading) (l : B034.Lakara) (p : Path) :
    p ∈ plans r l ↔ l = .lung ∧
      p.original ∈ B034.choices (stem r) .ordinary (ending r) ∧
      p ∈ paths p.original r (ending r) := by
  cases l
  · simp only [plans, B034.derive, B034.insertCli, if_true, B034.resolve,
      List.mem_flatMap, List.mem_map, true_and]
    constructor
    · rintro ⟨f,⟨a,h,rfl⟩,hp⟩
      have he : p.original = a := by
        cases a <;> simp only [paths] at hp
        · split at hp
          · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
            split <;> rfl
          · simp at hp
            subst p
            rfl
        · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
          split <;> rfl
        all_goals simp at hp
        all_goals subst p; rfl
      exact he.symm ▸ And.intro h hp
    · exact fun h => ⟨_, ⟨_, h.1, rfl⟩, h.2⟩
  all_goals simp [plans, B034.derive, B034.insertCli]

/-! ## Aṅ and caṅ

One lexical block supplies the edited aṅ base, the copied input to caṅ,
and the spelling of the unsuffixed root. Each renderer below is partial
outside the paths selected by `plans`. The short a of śva + a reflects
internal pararūpa. On the other path a root-internal consonant cluster
prevents mere y in the expanded base, despite the vowel of the copy.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.20.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.97.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.77.htm
-/

def angBase (b : B123.Block) : Option B177.Base := do
  let nucleus ← match b.vowel with
    | .a => some B177.Vowel.a
    | .i => some .i
    | .rv => some .vocalR
    | _ => none
  return ⟨b.onset.map (iast ∘ consonant), nucleus, b.coda.map (iast ∘ consonant)⟩

def ang (b : B123.Block) : List String :=
  match angBase b with
  | none => []
  | some x =>
    match (B177.beforeAng true x).reverse with
    | "c" :: "u" :: "a" :: rev => VowelJunction.surfaces (String.join rev.reverse)
        .internal false .a .u "ca"
    | "a" :: rev => VowelJunction.surfaces (String.join rev.reverse) .internal false .a .a ""
    | rev => [String.join rev.reverse ++ "a"]

def copyOnset : Sound → Char
  | .dh => B175.code (B200.onset true .dental true true)
  | x => B175.code x

def shortCopy (b : B123.Block) : Option (List Char) := do
  let x := B179.reduceCopy .other false (inputCopy b)
  let nucleus ← match x.v with
    | .a => some 'a' | .i => some 'i' | .u => some 'u' | _ => none
  return x.onset.map copyOnset ++ [nucleus]

def roman (xs : List Char) : String :=
  String.join (xs.map fun
    | 'A' => "ā" | 'I' => "ī" | 'S' => "ś" | 'z' => "ṣ"
    | 'D' => "dh" | 'G' => "gh" | 'f' => "ṛ"
    | c => String.singleton c)

def cangBody (d : B123.Copies) : List String :=
  match shortCopy d.first with
  | none => []
  | some ab =>
    let start := d.second.onset.map (B175.code ∘ consonant)
    match d.second.vowel, d.second.coda with
    | .aa, [] => VowelJunction.surfaces (roman (ab ++ start)) .internal false .aa .a ""
    | .i, [] | .u, [] =>
      let high := if d.second.vowel = .i then B155.High.i else .u
      (B155.rootStem .ordinary .verbal ab start high .lung ['a']).map
        fun y => roman y ++ "a"
    | _, _ => []

def copyStage (h : B123.Host) (a : B034.Substitute) : B123.Stage :=
  B123.advance (if a = .cang then .cang else .ordinary) (.root 0 h)

def cang (b : B123.Block) : List String :=
  match copyStage (.one b) .cang with
  | .copied d => cangBody d
  | _ => []

-- coverage: 6.1.11 | copying_iff | For any prepared unreplicated host the caṅ branch alone creates an earlier copy.
-- connects: Panini.Batch.B034 | Panini.Batch.B123 | copying_iff | Only one of the cli substitutes feeds the doubling operation.
theorem copying_iff (h : B123.Host) (a : B034.Substitute) :
    (copyStage h a).earlier = some (B123.double h).abhyaasa ↔ a = .cang := by
  cases a <;> simp [copyStage, B123.advance, B123.Stage.earlier]

-- coverage: 7.4.18 | shvi_contrast | The aṅ substitution on śvi feeds internal a plus a while caṅ instead preserves final i for iyaṅ.
-- coverage: 6.1.97 | shvi_contrast | Śva plus a gives one short a, contrasting ā plus a in the prepared dheṭ base with caṅ.
-- coverage: 6.4.77 | shvi_contrast | Cluster-initial śvi expands to śviy before the surviving caṅ vowel.
-- connects: Panini.Batch.B177 | Panini.Grammar.VowelJunction | shvi_contrast | Compute pararūpa in the aṅ base and savarṇadīrgha after the dheṭ copy.
-- connects: Panini.Batch.B179 | Panini.Batch.B155 | shvi_contrast | Edited first copy and cluster-sensitive second copy remain distinct.
theorem shvi_contrast :
    ang (block .svi) = ["śva"] ∧ cang (block .svi) = ["śiśviya"] ∧
    cang (block .dhet) = ["dadhā"] := by exact ⟨rfl,rfl,rfl⟩

/-! ## Consonant contacts and the sic ending

We expose just the relevant edge of the joint. Overt ksa contributes sa
after the initial marker has gone. At the other extreme a lost ksa lets
the dental of ta meet h directly. The s of sic in the śvi example is
also inaudible, but its history has already caused īṭ. Here 'I' is SLP1 ī.
The only s sites tested for ṣ in `contact` have following vocalic material.
The right context of B194.internal is unused for its affix case.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.58.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.96.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.28.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.45.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.73.htm
-/

def afterVelar (velar : Sound) : Sound :=
  (B194.internal .affix [.sound velar] []).pick false

def finishJoint : List Char → String
  | 'G' :: 'D' :: rest => iast (B200.before .velar true true .dh) ++ "dh" ++ roman rest
  | 'G' :: 's' :: rest =>
    let sib := afterVelar .gh
    iast (B200.before .velar true true sib) ++ iast sib ++ roman rest
  | 'k' :: 's' :: rest => "k" ++ iast (afterVelar .k) ++ roman rest
  | x :: xs => roman [x] ++ finishJoint xs
  | [] => ""

def contact (key : String) (body right : List Char) : List String :=
  match body.reverse with
  | [] => []
  | last :: pre =>
      (B187.forms (B187.verb key) ⟨pre.reverse, last, right⟩).map finishJoint

def ksa (r : Reading) (lost : Bool) (e : B034.Ending) : List String :=
  let xs := slp (block r)
  contact (String.mk xs) xs ((if lost then "" else "sa") ++ personal e).toList

-- coverage: 8.2.37 | milk_contact | Retained sa triggers aspiration transfer and the bare ta contact instead changes the following dental.
-- coverage: 8.2.40 | milk_contact | The t of exposed ta after duh becomes dh with subsequent voicing, unlike overt sa plus ta.
-- connects: Panini.Batch.B187 | Panini.Batch.B200 | milk_contact | Contrast the outcomes of gh before the sibilant and before the voiced aspirate.
theorem milk_contact :
    ksa (.duh true) false .ta = ["dhukṣata"] ∧
    ksa (.duh true) true .ta = ["dugdha"] := by exact ⟨rfl,rfl⟩

def sicEnding (xs : List Char) (e : B034.Ending) : List (List Char) :=
  match (personal e).toList with
  | [] => []
  | first :: rest => (B175.endings xs .sic .ordinary .usual
      { kind := .sarvaTin, first, rest, pit := true }).map B175.Affix.text

-- coverage: 3.4.100 | it_ending | Tip becomes a single t, which allows īṭ after sic.
-- coverage: 7.3.96 | it_ending | Every prepared sic body in the ordinary active third singular receives īṭ before t.
-- connects: Panini.Batch.B062 | Panini.Batch.B175 | it_ending | The single consonant condition is checked on the secondary ending.
theorem it_ending (xs : List Char) :
    personal .tip = "t" ∧ sicEnding xs .tip = [['I','t']] := by exact ⟨rfl,rfl⟩

def drsInputs : List B165.Base :=
  (B125.augmented B125.drsh false ⟨.s, false, true⟩).flatMap fun
    | [.d, .«ṛ», .a, .«ś»] =>
      (VowelJunction.surfaces "d" .internal false .r .a "S").filterMap fun s =>
        match s.toList.reverse with
        | 'S' :: nucleus :: rev => some ⟨String.mk rev.reverse,nucleus,"S",.plain⟩
        | _ => none
    | _ => []

def gradeInputs (r : Reading) : List B165.Base :=
  match r with
  | .drs => drsInputs
  | _ =>
    let b := block r
    let left := b.onset.map (B175.code ∘ consonant)
    let right := b.coda.map (B175.code ∘ consonant)
    match (slp b)[left.length]? with
    | some nucleus => [⟨String.mk left,nucleus,String.mk right,.plain⟩]
    | none => []

def grades (r : Reading) : List String :=
  (gradeInputs r).flatMap fun b => B165.sic b (r = .svi)

def withIt (xs tail : List Char) : List String :=
  let graded := B175.regular xs .simple {kind := .ardha, first := 'i', rest := ['s']}
  match graded.reverse, tail with
  | 'e' :: pre, ['I','t'] =>
    match B186.realizeS (.it []) .sic (.iit [.basic .t]) with
    | [.basic .i, .«ī», .basic .t] =>
      (VowelJunction.surfaces (roman pre.reverse) .internal false .e .i "").flatMap fun s =>
        VowelJunction.surfaces (String.mk s.toList.dropLast) .internal false .i .ii "t"
    | _ => []
  | _, _ => []

def sic (r : Reading) (e : B034.Ending) : List String :=
  (grades r).flatMap fun s =>
    (sicEnding s.toList e).flatMap fun tail =>
      if r = .svi then withIt s.toList tail
      else contact (String.mk (slp (block r))) s.toList ('s' :: tail)

-- coverage: 6.1.58 | sight_grade | Before sic dṛś inserts am, feeding yaṇ rather than the aṅ grade.
-- coverage: 7.2.3 | sight_grade | In draś and dah the last a of the consonant-final base lengthens before aniṭ active sic.
-- connects: Panini.Batch.B125 | Panini.Batch.B165 | sight_grade | Insertion changes the nucleus to which active sic strengthening applies.
theorem sight_grade :
    drsInputs.map B165.Base.stem = ["draS"] ∧ grades .drs = ["drAS"] ∧
    grades .dah = ["dAh"] ∧ sic .drs .tip = ["drākṣīt"] ∧ sic .dah .tip = ["dhākṣīt"] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- coverage: 7.2.5 | swelling | In śvi, iṭ-sic prevents vṛddhi and allows the regular guṇa and ay path.
-- coverage: 8.2.28 | swelling | The two augments remove the s in the śvi branch, with i and ī subsequently coalescing.
-- connects: Panini.Batch.B165 | Panini.Batch.B175 | swelling | Grade inhibition before iṭ-sic leaves i for guṇa in the realized verb.
-- connects: Panini.Batch.B186 | Panini.Grammar.VowelJunction | swelling | Only after sic loss do the augment vowels contract.
theorem swelling :
    grades .svi = ["Svi"] ∧ B165.sic ⟨"Sv",'i',"",.plain⟩ false = ["SvE"] ∧
    sic .svi .tip = ["śvayīt"] := by exact ⟨rfl,rfl,rfl⟩

/-! ## A trace for the complete ordinary sample

The sūtra on māṅ is a switch at the already analysed word. The caller
chooses an ordinary luṅ context, including the relation to māṅ, and gets
the verb alone. Every body starts in a consonant, so prefixing aṭ to
the independently calculated remainder needs no additional junction.
The augment function's first-character test agrees on these IAST onsets
and their SLP1 counterparts. `citation` lists the expected bodies before
prefixing aṭ and serves only as a specification.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.74.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.41.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.59.htm
-/

def body (r : Reading) (p : Path) : List String :=
  let e := ending r
  match p with
  | .ang => (ang (block r)).map (· ++ personal e)
  | .cang => (cang (block r)).map (· ++ personal e)
  | .ksa => ksa r false e
  | .ksaLuk => ksa r true e
  | .sic => sic r e
  | .sicLuk => [roman (slp (block r)) ++ personal e]

def addAugment (mang : Bool) (s : String) : String :=
  match s.toList with
  | [] => ""
  | x :: xs => String.mk (B154.augment .ordinary mang .lun x xs).1

def traces (r : Reading) (l : B034.Lakara) (mang : Bool) : List (Path × String) :=
  (plans r l).flatMap fun p => (body r p).map fun s => (p, addAugment mang s)

def citation : Reading → List (Path × String)
  | .duh false => [(.ksa,"dhukṣat")]
  | .duh true => [(.ksa,"dhukṣata"), (.ksaLuk,"dugdha")]
  | .lih => [(.ksa,"likṣat")]
  | .dah => [(.sic,"dhākṣīt")]
  | .slis .embrace => [(.ksa,"ślikṣat")]
  | .slis .adhesion => [(.ang,"śliṣat")]
  | .drs => [(.ang,"darśat"),(.sic,"drākṣīt")]
  | .sri => [(.cang,"śiśriyat")]
  | .dru => [(.cang,"dudruvat")]
  | .sru => [(.cang,"susruvat")]
  | .dhet => [(.cang,"dadhāt"),(.sic,"dhāsīt"),(.sicLuk,"dhāt")]
  | .svi => [(.ang,"śvat"),(.cang,"śiśviyat"),(.sic,"śvayīt")]
  | .vac => [(.ang,"vocat")]

def realize (mang : Bool) (z : Path × String) : Path × String :=
  (z.1, if mang then z.2 else "a" ++ z.2)

-- coverage: 3.1.44 | trace_exact | Dah has regular sic, visible with īṭ despite its shared h ending with duh and lih.
-- coverage: 3.1.45 | trace_exact | Duh and lih give the ksa paths, contrasting dah with non-ik penult.
-- coverage: 3.1.46 | trace_exact | The same lexical śliṣ gives ślikṣat or śliṣat according to the supplied sense.
-- coverage: 3.1.55 | trace_exact | In the adhesion sense the puṣādi path gives active śliṣat without ksa.
-- coverage: 3.1.47 | trace_exact | Dṛś blocks ksa but retains the two genuinely different bodies darśat and drākṣīt.
-- coverage: 3.1.57 | trace_exact | In active dṛś both optional aṅ and ordinary sic survive to the personal ending.
-- coverage: 7.4.16 | trace_exact | In adarśat the aṅ branch turns the internal ṛ of dṛś to ar.
-- coverage: 3.1.48 | trace_exact | Śri, dru and sru select only caṅ in the three active agentive citations.
-- coverage: 3.1.52 | trace_exact | In the active singular of vac the aṅ path alone gives vocat.
-- coverage: 7.4.20 | trace_exact | Inserted u after the vowel of vac undergoes guṇa on the way to avocat.
-- coverage: 7.3.73 | trace_exact | Only middle duh in this selection shows both ksa retention and ksa loss.
-- coverage: 6.4.71 | trace_exact | Each unprefixed consonant-initial citation receives aṭ in ordinary luṅ without māṅ.
-- coverage: 6.4.74 | trace_exact | The supplied māṅ relation suppresses the augment without eliminating a stem alternative.
-- connects: Panini.Batch.B034 | Panini.Batch.B177 | trace_exact | The choice of aṅ feeds different edits of vac, dṛś and śvi.
-- connects: Panini.Batch.B034 | Panini.Batch.B154 | trace_exact | Each surviving third singular body takes the augment appropriate to its context.
-- connects: Panini.Batch.B174 | Panini.Batch.B187 | trace_exact | Ksa loss changes the root's right neighbor and its aspiration in middle duh.
-- connects: Panini.Batch.B187 | Panini.Batch.B194 | trace_exact | Velar contact feeds affix s retroflexion both under ksa and after dṛś with sic.
-- connects: Panini.Batch.B034 | Panini.Derivation.Reduplication | trace_exact | The selected caṅ paths feed the same lexical block to copy reduction and expansion.
theorem trace_exact (r : Reading) (l : B034.Lakara) (mang : Bool) :
    traces r l mang = if l = .lung then (citation r).map (realize mang) else [] := by
  cases l
  · cases mang <;> cases r <;> try cases ‹Bool›
    all_goals try cases ‹B034.Contact›
    all_goals rfl
  all_goals rfl

theorem inverse (r : Reading) (l : B034.Lakara) (mang : Bool) (p : Path) (w : String) :
    (p, w) ∈ traces r l mang ↔ l = .lung ∧
      ∃ b, (p, b) ∈ citation r ∧ (if mang then b else "a" ++ b) = w := by
  rw [trace_exact]
  split <;> simp_all [realize]
  exact ⟨fun ⟨_,b,h,e,hw⟩ => ⟨b,e ▸ h,hw⟩, fun ⟨b,h,hw⟩ => ⟨p,b,h,rfl,hw⟩⟩

/-! ## Counting and reading back a derivation -/

theorem paths_preserved (r : Reading) (mang : Bool) :
    (traces r .lung mang).map Prod.fst = plans r .lung ∧
    ((traces r .lung mang).map Prod.snd).Nodup := by
  rw [trace_exact]
  cases mang <;> cases r <;> try cases ‹Bool›
  all_goals try cases ‹B034.Contact›
  all_goals exact ⟨rfl, by decide⟩

-- coverage: 3.1.49 | three_forms | Both dheṭ and śvi give three distinct readings, but only śvi gets three replacements of cli.
-- coverage: 3.1.58 | three_forms | Śvi alone has optional aṅ alongside caṅ and sic in this inventory.
-- coverage: 2.4.78 | three_forms | Optional sic deletion explains the extra form of dheṭ, including the unaugmented context.
-- connects: Panini.Batch.B031 | Panini.Batch.B034 | three_forms | Counting initial choices misses the second sic result of dheṭ.
theorem three_forms (r : Reading) (mang : Bool) :
    ((traces r .lung mang).length = 3 ↔ r = .dhet ∨ r = .svi) ∧
    (3 ≤ (B034.choices (stem r) .ordinary (ending r)).length ↔ r = .svi) ∧
    (.sicLuk ∈ (traces r .lung mang).map Prod.fst ↔ r = .dhet) := by
  have h := (paths_preserved r mang).1
  rw [h, ← List.length_map (f := Prod.fst), h, B034.threeChoicesIff]
  cases r <;> try cases ‹Bool›
  all_goals try cases ‹B034.Contact›
  all_goals decide

def readings : List Reading :=
  [.duh false,.duh true,.lih,.dah,.slis .embrace,.slis .adhesion,.drs,
    .sri,.dru,.sru,.dhet,.svi,.vac]

def table : List (String × Reading × Bool × Path) :=
  readings.flatMap fun r => [false,true].flatMap fun mang =>
    ((citation r).map (realize mang)).map fun z => (z.2,r,mang,z.1)

def parse (w : String) : Option (Reading × Bool × Path) := table.lookup w

theorem left_inverse (r : Reading) (mang : Bool) :
    ∀ z ∈ traces r .lung mang, parse z.2 = some (r,mang,z.1) := by
  rw [trace_exact]
  cases mang <;> cases r <;> try cases ‹Bool›
  all_goals try cases ‹B034.Contact›
  all_goals decide

theorem parse_iff (r : Reading) (mang : Bool) (p : Path) (w : String) :
    parse w = some (r,mang,p) ↔ (p,w) ∈ traces r .lung mang := by
  refine ⟨?_, fun h => left_inverse r mang (p,w) h⟩
  intro h
  obtain ⟨l₁,l₂,he,_⟩ := List.lookup_eq_some_iff.mp h
  have mem : (w,r,mang,p) ∈ table := by rw [he]; simp
  obtain ⟨r',_,hm⟩ := List.mem_flatMap.mp mem
  obtain ⟨m',_,hz⟩ := List.mem_flatMap.mp hm
  obtain ⟨⟨p',w'⟩,hc,hz⟩ := List.mem_map.mp hz
  simp only [Prod.mk.injEq] at hz
  rcases hz with ⟨rfl,rfl,rfl,rfl⟩
  rw [trace_exact, if_pos rfl]
  exact hc

theorem no_mixed_history :
    parse "adadhāt" = some (.dhet,false,.cang) ∧
    parse "adhāt" = some (.dhet,false,.sicLuk) ∧
    parse "śvayīt" = some (.svi,true,.sic) ∧
    parse "aśvāt" = none ∧ parse "adṛkṣat" = none := by decide

/-! ## Register and the input actually given to cli

Here the output is a stem with its replacement and, on caṅ, the
availability of a copy. We stop before the personal ending. The
Kāśikā illustrates Vedic gup with a second dual. We check the same
selection in third-person contexts without extrapolating that citation's
augment behavior or recovering all sic allomorphs. For ṇi the independently
prepared host is supplied to test the trigger only, without claiming the
details of shortening, omission of ṇi or san-like treatment in those roots.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.26.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.28.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.31.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.32.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.51.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.60.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.62.htm
-/

def prepared (x : B033.Stem) : Option B034.Stem :=
  if B033.isDhatu x then
    match x with
    | .bare (.verb "gup") => some .gup
    | .add (.bare (.verb "gup")) (.sanadi .Aya) => some .gopaya
    | .add (.bare (.verb key)) (.sanadi .Ric) =>
      match key with
      | "Una" => some (.ni .una)
      | "Dvan" => some (.ni .dhvan)
      | "il" => some (.ni .il)
      | "ard" => some (.ni .ard)
      | "pac" => some (.ni .other)
      | _ => none
    | _ => none
  else none

def routes (key : String) (m : B033.Meaning) (reg : B034.Register) (e : B034.Ending) :
    List (B034.Stem × B034.Substitute) :=
  ((B033.derive (.verb key) m .ardhadhatuka).filterMap prepared).flatMap fun s =>
    (B034.derive s reg .lung e).map fun f => (f.stem,f.infixSlot)

def protect (reg : B034.Register) (e : B034.Ending) : List String :=
  (routes "gup" .inherent reg e).filterMap fun z =>
    if z.1 = .gup then
      match copyStage (.one ⟨[.g],.u,[.p]⟩) z.2 with
      | .copied d => (shortCopy d.first).map fun ab =>
        roman (ab ++ slp d.second) ++ "a"
      | _ => none
    else none

-- coverage: 3.1.28 | protection | The āya extension of gup supplies a second stem for the aorist, and this extension takes sic.
-- coverage: 3.1.31 | protection | The bare alternative to āya is necessary for the Vedic reduplicated base.
-- coverage: 3.1.50 | protection | Only the Vedic bare branch includes jugupa, beside sic on both bare and derived stems.
-- coverage: 7.4.62 | protection | The g of the earlier gup copy becomes j, while the second g remains.
-- connects: Panini.Batch.B033 | Panini.Batch.B034 | protection | The bare and āya stems diverge under the Vedic caṅ selection.
-- connects: Panini.Batch.B034 | Panini.Batch.B179 | protection | Only the bare Vedic branch gives gup to the copy reduction that produces ju.
theorem protection (reg : B034.Register) (e : B034.Ending) :
    routes "gup" .inherent reg e =
      (if reg = .vedic then [(.gopaya,.sic),(.gup,.cang),(.gup,.sic)]
       else [(.gopaya,.sic),(.gup,.sic)]) ∧
    protect reg e = (if reg = .vedic then ["jugupa"] else []) := by
  cases reg <;> exact ⟨rfl,rfl⟩

def causativeStages (key : String) (reg : B034.Register) (e : B034.Ending)
    (h : B123.Host) : List B123.Stage :=
  (routes key .cause reg e).map fun z => copyStage h z.2

-- coverage: 3.1.26 | causative_switch | The causative derivation produces a ṇi input for all five selected roots.
-- coverage: 3.1.51 | causative_switch | On four named ṇi inputs, Vedic sic replaces the ordinary caṅ trigger. Pac remains a caṅ control.
-- connects: Panini.Batch.B033 | Panini.Batch.B123 | causative_switch | Determine whether a supplied host is doubled from the causative input and register.
theorem causative_switch (key : String) (hk : key ∈ ["Una","Dvan","il","ard","pac"])
    (reg : B034.Register) (e : B034.Ending) (h : B123.Host) :
    (routes key .cause reg e).map Prod.snd =
      (if reg = .vedic ∧ key ≠ "pac" then [.sic] else [.cang]) ∧
    causativeStages key reg e h =
      (if reg = .vedic ∧ key ≠ "pac" then [.root 0 h] else [.copied (B123.double h)]) := by
  simp at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> cases reg <;> exact ⟨rfl,rfl⟩

end Panini.Derivation.AoristFormation
