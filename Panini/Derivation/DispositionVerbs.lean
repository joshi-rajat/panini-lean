import Panini.Derivation.AgentNoun
import Panini.Derivation.AgentNouns
import Panini.Batch.B015
import Panini.Batch.B033
import Panini.Batch.B065
import Panini.Batch.B153
import Panini.Batch.B180
import Panini.Batch.B181
import Panini.Batch.B200

/-!
# Characteristic agents from motion, sound and the adjacent lexical lists

Each query tests one local affix family in the ordinary present-agent
domain of AgentNoun. We retain the difference between a simple root and
a derived verbal base. The lexical readings are supplied. A transitive
use includes an understood object even if no object word is pronounced.
Only the movement application below infers objects, from an exhaustive
analysis of the participants and effects under B015. No general ruling
on competition with other agent affixes, accent, or sentence sandhi.

Kāśikāvṛtti and Nyāsa on the local contrasts
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.134.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.146.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.147.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.148.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.149.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.150.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.151.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.152.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.153.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.154.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.155.htm
* https://avg-sanskrit.org/sutras/3-2-156.html
-/

namespace Panini.Derivation.DispositionVerbs
open Panini.Batch
open B048 (Context)

abbrev usual := AgentNoun.reference

/-!
## Expanding the two glides

After removal of the markers we have the nasal yu and vu units of
7.1.1. Only vuñ has the ñ that can lengthen a penultimate a. The
simple guṇa computation is used outside intervening special rules.
All affixes in this window start with a vowel after expansion.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
-/

inductive Ending where
  | yuc | vun
  deriving DecidableEq, Repr

def Ending.segments : Ending → List B006.Segment
  | .yuc => [.audible .y,.audible .u,.indicator .c]
  | .vun => [.audible .v,.audible .u,.indicator .«ñ»]

def Ending.tail (k : Ending) : List Char :=
  B159.glideAffix true ((B006.residual k.segments).map B175.code)

def Ending.marker (k : Ending) : B170.Marker :=
  if .indicator .«ñ» ∈ k.segments then .nyit else .plain

def graded (k : Ending) (b : List Char) : List Char :=
  let input := B170.strengthen (.ordinary k.marker) b
  let aff : B175.Affix := { kind := .ardha, first := k.tail.headD ' ', rest := k.tail.tail }
  let core := B175.regular input .simple aff
  match core.reverse with
  | 'o' :: rest => rest.reverse ++ (B126.beforeVowel (.p .o)).map (fun x => B175.code x.radical)
  | _ => core

/-- SLP1 spelling. The only target of ṇatva in this window is the n of ana. -/
def attached (pre b : List Char) (k : Ending) : String :=
  let core := pre ++ graded k b
  let ending := match k.tail with
    | ['a','n','a'] => ['a',B197.inPada (core ++ ['a']),'a']
    | xs => xs
  String.mk (core ++ ending)

-- coverage: 7.1.1 | glide_contrast | Nasal yu and vu survive marker loss as the inputs to two different substitutions.
-- connects: Panini.Batch.B006 | Panini.Batch.B159 | glide_contrast | The suffix inventory preserves the technical distinction between yuc and vuñ.
theorem glide_contrast :
    Ending.yuc.tail = "ana".toList ∧ Ending.vun.tail = "aka".toList ∧
    Ending.yuc.marker = .plain ∧ Ending.vun.marker = .nyit := by decide

/-!
## Two yaṅ stems

The winding-motion sense is checked before the named entry in 3.2.150.
The reduplicate has short a under nuk. The two spellings below follow
the pada-like option for the nasal in the Kāśikā on 7.4.85. We take
the augment as anusvāra at this late spelling step, leaving both M
and the homorganic nasal. The Nyāsa on 3.2.150 traces the loss of ya.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.83.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.85.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.49.htm
-/

inductive Walk where
  | kram | dram
  deriving DecidableEq, Repr

def Walk.root : Walk → B181.Base
  | .kram => ⟨["k","r"],.a,["m"]⟩
  | .dram => ⟨["d","r"],.a,["m"]⟩

def Walk.first : Walk → Sound
  | .kram => .k | .dram => .d

def Walk.copy (w : Walk) : B181.Copy :=
  let onset := if w = .kram then B180.kOnset .ordinary .yang .other else "d"
  let seed : B181.Copy := ⟨onset,.a⟩
  let aug : B180.Addition :=
    if "n" ∈ B181.additions .yang seed w.root then .nuk else .none
  let out := B180.intensiveCopy .yang aug (B180.reduced onset .a)
  ⟨onset,if out.vowel = .aa then .longA else .a⟩

def nasal (w : Walk) (copy : String) : List (List Char) :=
  match copy.toList.reverse with
  | 'n' :: rest => (B200.parasavarna .anusvara w.first true).filterMap fun
    | .anusvara => some (rest.reverse ++ ['M'])
    | .bare seg => some (rest.reverse ++ [B175.code seg])
    | _ => none
  | _ => [copy.toList]

def intensive (w : Walk) (mode : B033.Meaning) : List (List Char) :=
  let first := B033.Base.verb w.root.text
  if B033.extended first .yaN ∈ B033.derive first mode .ardhadhatuka then
    (B181.intensive .yang w.copy w.root).flatMap fun (copy,stem) =>
      (nasal w copy).flatMap fun front => B153.yaForms (front ++ stem.text.toList) .yang
  else []

-- coverage: 7.4.85 | copies | Both motion roots receive the nasal augment after their a-final copies.
-- coverage: 7.4.83 | copies | The k-marked augment prevents the general long a of the intensive copy.
-- connects: Panini.Batch.B180 | Panini.Batch.B181 | copies | The independently determined augment is inspected before assigning copy quantity.
theorem copies (w : Walk) :
    w.copy.vowel = .a ∧
    B181.intensive .yang w.copy w.root = [(if w = .kram then "can" else "dan",w.root)] ∧
    (B180.intensiveCopy .yang .none (B180.reduced w.copy.onset .a)).vowel = .aa := by
  cases w <;> decide

-- coverage: 3.1.23 | intensive_eq | The yaṅ route for kram and dram needs winding motion. Repetition or intensity by itself fails.
-- coverage: 6.4.49 | intensive_eq | Both intensive stems lose ya after their consonant-final root before yuc.
-- connects: Panini.Batch.B033 | Panini.Batch.B153 | intensive_eq | Only licensed yaṅ histories reach the suffixal ya loss operation.
-- connects: Panini.Batch.B181 | Panini.Batch.B200 | intensive_eq | Anusvāra and the homorganic spelling are both available under the commentary option on nuk.
theorem intensive_eq (w : Walk) (m : B033.Meaning) :
    intensive w m =
      if m = .crooked then
        match w with
        | .kram => ["caMkram".toList,"caNkram".toList]
        | .dram => ["daMdram".toList,"dandram".toList]
      else [] := by
  cases w <;> cases m <;> decide

/-!
## Inherited yuc on an explicit lexicon

Simple motion and sound readings are separated from the ju list.
The san formation jugupsa is supplied, including its final a and the
anudātta marker carried from the root as in the Nyāsa on 3.2.149.
The veto on a final y is applied to the lexical root. The ya of yaṅ
in 3.2.150 is separate from that root, as the preceding calculation
requires. For pra-ju we follow the Nyāsa on 3.2.156 in preferring ini
over yuc. The controls vary transitivity while holding the sense fixed,
without asserting that every combination is a lexical usage.
-/

inductive Excluded where
  | knuy | sud | dip | diks
  deriving DecidableEq, Repr

inductive Verb where
  | cal | cup | ru | path | vrt | vrdh | edh | jugupsa
  | walk (w : Walk) (intended : Option B033.Meaning)
  | krudh | rus | mand | ju (pra : Bool)
  | las | pat | pad
  | blocked (x : Excluded)
  deriving DecidableEq, Repr

def Verb.slp : Verb → String
  | .cal => "cal" | .cup => "cup" | .ru => "ru" | .path => "paW"
  | .vrt => "vft" | .vrdh => "vfD" | .edh => "eD" | .jugupsa => "jugupsa"
  | .walk w _ => w.root.text
  | .krudh => "kruD" | .rus => "ruz" | .mand => "maRq" | .ju _ => "ju"
  | .las => "laz" | .pat => "pat" | .pad => "pad"
  | .blocked .knuy => "knUy" | .blocked .sud => "sUd"
  | .blocked .dip => "dIp" | .blocked .diks => "dIkz"

def Verb.sense : Verb → B046.Sense
  | .cal | .cup | .walk .. | .ju _ | .pat => .movement
  | .ru | .path | .blocked .knuy => .sound
  | .krudh | .rus => .anger
  | .mand => .ornament
  | _ => .other

def Verb.low : Verb → Bool
  | .vrt | .vrdh | .edh | .jugupsa | .pad | .blocked _ => true
  | _ => false

def Verb.base (x : Verb) (obj : Bool) : B046.Base :=
  {root := (AgentNouns.spell x.slp).getD "", sense := x.sense
   form := match x with | .walk _ (some _) => .yan | _ => .simple
   pre := if x = .ju true then [.pra] else []
   transitive := obj, anudattaIt := x.low}

def Verb.later (x : Verb) : B047.Base :=
  {text := (x.base false).root, pre := if x = .ju true then "pra" else ""
   stage := match x with | .walk _ (some _) => .yang | .jugupsa => .san | _ => .primary}

def Verb.cores (x : Verb) : List (List Char) :=
  match x with
  | .walk w (some m) => intensive w m
  | .jugupsa => [B153.loseA x.slp.toList]
  | _ => [x.slp.toList]

def yuc (c : Context) (x : Verb) (obj : Bool) : List String :=
  if AgentNoun.inheritedYuc c false (x.base obj) &&
      (B047.derive (AgentNoun.middle c false) x.later .ini).isNone then
    x.cores.filterMap (fun b => AgentNouns.spell (attached [] b .yuc))
  else []

-- connects: Panini.Derivation.AgentNoun | Panini.Batch.B047 | agent_gate | The inherited screen and the independently obtained ini override have the same scope on every input.
theorem agent_gate (c : Context) (x : Verb) (obj : Bool) :
    yuc c x obj = if B048.characteristicAgent c then yuc usual x obj else [] := by
  have equivalent : AgentNoun.inheritedYuc c false (x.base obj) =
      (B048.characteristicAgent c && AgentNoun.inheritedYuc usual false (x.base obj)) := by
    rw [Bool.eq_iff_iff]
    simp only [AgentNoun.yuc_iff,Bool.and_eq_true,
      show B048.characteristicAgent usual = true by rfl, true_and]
  have same (h : B048.characteristicAgent c = true) :
      B047.derive (AgentNoun.middle c false) x.later .ini =
        B047.derive (AgentNoun.middle usual false) x.later .ini := by
    obtain ⟨t,r,p⟩ := c
    cases t <;> cases r <;> cases p <;> first | rfl | contradiction
  unfold yuc
  rw [equivalent]
  cases gate : B048.characteristicAgent c with
  | false => rfl
  | true => rw [same gate]; rfl

def nomA (s : String) : List String :=
  match s.toList.reverse with
  | 'a' :: cs => Grammar.Paradigm.forms (String.mk cs.reverse) .masc .nom .sg
  | _ => []

def subjects (c : Context) (x : Verb) (obj : Bool) : List String :=
  (yuc c x obj).flatMap nomA

theorem subjects_gate (c : Context) (x : Verb) (obj : Bool) :
    subjects c x obj = if B048.characteristicAgent c then subjects usual x obj else [] := by
  unfold subjects
  rw [agent_gate c]
  cases B048.characteristicAgent c <;> rfl

-- coverage: 3.2.148 | motion_sound | The two movement examples and ru give their yuc forms only on the objectless reading. Transitive paṭh is excluded.
-- coverage: 6.1.78 | motion_sound | Guṇa o is realized as av before the expanded ending in ravaṇa.
-- connects: Panini.Derivation.AgentNoun | Panini.Grammar.Paradigm | motion_sound | Carry the screened motion and sound choices through the actual masculine nominative.
-- connects: Panini.Batch.B175 | Panini.Batch.B197 | motion_sound | Guṇa of the light penult in cup and of final u in ru precedes assignment of n or ṇ.
theorem motion_sound (obj : Bool) :
    subjects usual .cal obj = (if obj then [] else ["calanaḥ"]) ∧
    subjects usual .cup obj = (if obj then [] else ["copanaḥ"]) ∧
    subjects usual .ru obj = (if obj then [] else ["ravaṇaḥ"]) ∧
    subjects usual .path true = [] := by
  cases obj <;> decide +kernel

-- coverage: 3.2.149 | low_initial | Anudātta it and consonant onset include two ṛ roots and the vowel-final san base, excluding vowel-initial edh.
-- connects: Panini.Batch.B046 | Panini.Batch.B153 | low_initial | Judge onset before the supplied san base loses its final short a.
theorem low_initial (obj : Bool) :
    subjects usual .vrt obj = (if obj then [] else ["vartanaḥ"]) ∧
    subjects usual .vrdh obj = (if obj then [] else ["vardhanaḥ"]) ∧
    subjects usual .jugupsa obj = (if obj then [] else ["jugupsanaḥ"]) ∧
    subjects usual .edh obj = [] := by
  cases obj <;> decide +kernel

-- coverage: 3.2.151 | anger_adornment | Krudh and ruṣ in anger and maṇḍ in adornment circumvent the object restriction of 148–149.
-- connects: Panini.Batch.B046 | Panini.Batch.B197 | anger_adornment | The semantic license is shared while the suffix nasal contrasts after dh, ṣ and ḍ.
theorem anger_adornment (obj : Bool) :
    subjects usual .krudh obj = ["krodhanaḥ"] ∧
    subjects usual .rus obj = ["roṣaṇaḥ"] ∧
    subjects usual .mand obj = ["maṇḍanaḥ"] := by
  cases obj <;> decide +kernel

-- coverage: 3.2.152 | exclusions | The y-final knūy in its sound sense is excluded despite a positive earlier proposal.
-- coverage: 3.2.153 | exclusions | Sūd, dīp and dīkṣ each pass the initial marker test before the lexical veto.
-- connects: Panini.Derivation.AgentNoun | Panini.Batch.B047 | exclusions | The veto removes the whole inflected yuc output while leaving independent dīpra available.
theorem exclusions (x : Excluded) :
    .yuc ∈ AgentNoun.early usual false ((Verb.blocked x).base false) ∧
    subjects usual (.blocked x) false = [] ∧
    B047.derive (AgentNoun.middle usual false) (Verb.blocked x).later .ra =
      if x = .dip then some "dīpra" else none := by
  cases x <;> decide +kernel

/-!
## Karman and the source of the motion reading

For the two movement bases we use the going frame with direct objects
only. The full list of affected entities, including any implicit goal,
is available independently of the choice of yaṅ. We do not identify
accusative case alone with objecthood.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.50.htm
-/

def takesObject (f : B015.Pursuit) : Bool :=
  f.affected.any fun target => decide (B015.direct .go f target = some .karman)

theorem objects_iff (f : B015.Pursuit) :
    takesObject f = true ↔ ∃ x, B015.direct .go f x = some .karman := by
  simp only [takesObject,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨x,_,h⟩
    exact ⟨x,h⟩
  · rintro ⟨x,h⟩
    refine ⟨x,?_,h⟩
    by_cases hz : f.wish f.actor x = 0
    · exact ((B015.unintended_object .go f x hz).mp h).1
    · exact ((B015.intended_object .go f x (Nat.pos_of_ne_zero hz)).mp h).1

def Walk.plain : Walk → String
  | .kram => "kramaṇaḥ" | .dram => "dramaṇaḥ"

def Walk.winding : Walk → List String
  | .kram => ["caṃkramaṇaḥ","caṅkramaṇaḥ"]
  | .dram => ["daṃdramaṇaḥ","dandramaṇaḥ"]

theorem walk_words (w : Walk) (mode : Option B033.Meaning) (obj : Bool) :
    subjects usual (.walk w mode) obj =
      match mode with
      | none => if obj then [] else [w.plain]
      | some m => if m = .crooked then w.winding else [] := by
  cases mode with
  | none => cases w <;> cases obj <;> decide +kernel
  | some m =>
    by_cases h : m = .crooked
    · subst m
      cases w <;> cases obj <;> decide +kernel
    · simp [subjects,yuc,Verb.cores,intensive_eq,h]

def going (c : Context) (w : Walk) (f : B015.Pursuit) (m : Option B033.Meaning) :=
  subjects c (.walk w m) (takesObject f)

-- coverage: 3.2.148 | object_boundary | Simple motion in this direct-object fragment requires absence of a designated karman.
-- coverage: 3.2.150 | object_boundary | Winding motion expressed by yaṅ on kram and dram admits yuc even with karman, following the Kāśikā.
-- connects: Panini.Batch.B015 | Panini.Batch.B046 | object_boundary | Derive the transitivity gate on the simple movement branch from the going frame.
-- connects: Panini.Batch.B033 | Panini.Derivation.AgentNoun | object_boundary | The semantic condition on yaṅ cannot be waived by membership in the ju list.
theorem object_boundary (c : Context) (w : Walk) (f : B015.Pursuit)
    (m : B033.Meaning) :
    (w.plain ∈ going c w f none ↔ B048.characteristicAgent c = true ∧
      ¬∃ x, B015.direct .go f x = some .karman) ∧
    going c w f (some m) =
      if B048.characteristicAgent c = true ∧ m = .crooked then w.winding else [] := by
  simp only [going, subjects_gate c, walk_words, ← objects_iff]
  cases B048.characteristicAgent c <;> cases takesObject f <;> simp

def inferObjects (w : Walk) (word : String) : List Bool :=
  [false,true].filter fun obj =>
    ((subjects usual (.walk w none) obj) ++
      (subjects usual (.walk w (some .crooked)) obj)).contains word

/-- The simple derivative identifies the objectless branch. For both
spellings of the intensive, the presence of an object is unrecoverable. -/
theorem infer_objects (w : Walk) (word : String) :
    inferObjects w word =
      if word ∈ w.winding then [false,true] else if word = w.plain then [false] else [] := by
  by_cases hi : word ∈ w.winding <;> by_cases hp : word = w.plain <;>
    simp [inferObjects,List.filter_cons,walk_words,List.contains_iff_mem,hi,hp] at * <;> simp_all

example :
    let f : B015.Pursuit := ⟨0,[1,2],fun _ _ => 0,
      fun x => if x = 2 then .reached else .accompanying⟩
    going usual .kram f none = [] ∧
    going usual .kram f (some .crooked) = ["caṃkramaṇaḥ","caṅkramaṇaḥ"] ∧
    going usual .kram f (some .repeated) = [] := by decide +kernel

/-!
## Vuñ and the neighboring specific affixes

The causative samples start with their ṇi history available. The input
to grade and spelling has already lost the i of ṇi, following the
analysis cited under 3.2.146. We compare only the vuñ history here.
The spelling -aka alone cannot establish that history.
-/

inductive Prior where
  | none | aa | pari | vi
  deriving DecidableEq, Repr

def Prior.particles : Prior → List B046.Particle
  | .none => [] | .aa => [.aa] | .pari => [.pari] | .vi => [.vi]

def Prior.slp : Prior → String
  | .none => "" | .aa => "A" | .pari => "pari" | .vi => "vi"

inductive VunRoot where
  | klis | ksip | rat | vad | nas | krus | div
  deriving DecidableEq, Repr

def VunRoot.slp : VunRoot → String
  | .klis => "kliS" | .ksip => "kzip" | .rat => "raw"
  | .vad => "vad" | .nas => "naS" | .krus => "kruS" | .div => "div"

def vun (c : Context) (r : VunRoot) (p : Prior) (caused : Bool) : List String :=
  let b : B046.Base :=
    {root := (AgentNouns.spell r.slp).getD "", pre := p.particles,
     form := if caused then .ni else .simple}
  if .vun ∈ AgentNoun.early c false b then
    ((AgentNouns.spell (attached p.slp.toList r.slp.toList .vun)).toList).flatMap nomA
  else []

-- coverage: 3.2.146 | vun_words | Compare the ṇi histories of pari-vad and vi-naś against simple kliś, pari-kṣip and pari-raṭ.
-- coverage: 7.2.116 | vun_words | The ñ-marked affix gives a long penultimate in pari-rāṭaka, distinct from the mid vowel of pari-kṣepaka.
-- connects: Panini.Batch.B046 | Panini.Batch.B170 | vun_words | Apply the grade conditioned by vuñ to lexically and derivationally eligible bases.
-- connects: Panini.Batch.B159 | Panini.Batch.B175 | vun_words | Vu supplies aka after root guṇa on i in kliś and kṣip.
theorem vun_words (caused : Bool) :
    vun usual .vad .pari caused = (if caused then ["parivādakaḥ"] else []) ∧
    vun usual .nas .vi caused = (if caused then ["vināśakaḥ"] else []) ∧
    vun usual .klis .none caused = (if caused then [] else ["kleśakaḥ"]) ∧
    vun usual .ksip .pari caused = (if caused then [] else ["parikṣepakaḥ"]) ∧
    vun usual .rat .pari caused = (if caused then [] else ["parirāṭakaḥ"]) := by
  cases caused <;> decide +kernel

-- coverage: 3.2.147 | prefixed_vun | In the sampled ā and pari frames only simple kruś and ṇi-div give the prefixed outputs. Both bare controls fail.
-- connects: Panini.Batch.B046 | Panini.Batch.B175 | prefixed_vun | Condition guṇa and vuñ on both the preverb and the history of the base.
theorem prefixed_vun (p : Prior) (h : p ≠ .vi) (caused : Bool) :
    let pre := if p = .aa then "ā" else "pari"
    vun usual .krus p caused =
      (if p = .none ∨ caused then [] else [pre ++ "krośakaḥ"]) ∧
    vun usual .div p caused =
      (if p = .none ∨ !caused then [] else [pre ++ "devakaḥ"]) := by
  cases p <;> cases caused <;> first | contradiction | decide +kernel

def uka (c : Context) (x : Verb) : List String :=
  (B047.derive (AgentNoun.middle c false) x.later .ukan).toList.flatMap nomA

/-- Side-by-side local proposals, without assuming free alternation in
every sentence. Pad is discussed explicitly under 3.2.150. -/
-- coverage: 3.2.154 | two_grades | Laṣ, pat and pad support the marked ukañ grade in contrast with the yuc grade.
-- coverage: 3.2.150 | two_grades | The three named bare bases give yuc regardless of the object test.
-- connects: Panini.Batch.B047 | Panini.Batch.B170 | two_grades | Check the independent ukañ base edits against strengthening in a ñit context.
theorem two_grades (x : Verb) (h : x ∈ [.las,.pat,.pad]) (obj : Bool) :
    let core := B170.strengthen (.ordinary .nyit) x.slp.toList
    uka usual x = (AgentNouns.spell (String.mk core ++ "uka")).toList.flatMap nomA ∧
    uka usual x ≠ [] ∧ subjects usual x obj ≠ [] ∧
    uka usual x ≠ subjects usual x obj := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> cases obj <;> decide +kernel

/-- The first list compares the singulars. The second records only
the dual of a successful ini analysis. For this root the unmodified
spelling of prajavin is common to SLP1 and IAST. -/
def juForms (c : Context) (pra obj : Bool) : List String × List String :=
  let x := Verb.ju pra
  let ini := (B047.derive (AgentNoun.middle c false) x.later .ini).toList
  let sg := (ini.flatMap (fun w => AgentNouns.nNominal w.toList false)).filterMap AgentNouns.spell
  let du := (ini.flatMap (B151.noun .ordinary .au ·)).map (· ++ B063.sup .nom .du)
  (subjects c x obj ++ sg, du)

-- coverage: 3.2.156 | ju_forms | Pra selects prajavī and prajavinau in place of the bare ju yuc history.
-- connects: Panini.Batch.B047 | Panini.Derivation.AgentNouns | ju_forms | Feed the ini base to the singular lengthening and final n loss routine.
-- connects: Panini.Batch.B047 | Panini.Batch.B151 | ju_forms | The same in stem retains short i and n in the strong dual.
theorem ju_forms (pra obj : Bool) :
    juForms usual pra obj = if pra then (["prajavī"],["prajavinau"]) else (["javanaḥ"],[]) := by
  cases pra <;> cases obj <;> decide +kernel

theorem ini_preempts :
    AgentNoun.inheritedYuc usual false ((Verb.ju true).base false) = true ∧
    subjects usual (.ju true) false = [] ∧
    B047.derive B047.usual (Verb.ju true).later .ini = some "prajavin" := by
  decide +kernel

/-!
## The marker on ṣākan

Here vṛ is the vṛṅ entry of 3.2.155. The feminine is the ordinary
ṣit continuation, with the supplied stem outside other special rules.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.41.htm
-/

def sakanPieces : List B008.Piece :=
  B008.analyse (.affix false false)
    [.c .ss, B008.oral .aa, .c (.stop .velar .voiceless), B008.oral .a,
     .c (.stop .dental .nasal)]

def sakanMarker : Option Char :=
  if .marker (.c .ss) ∈ sakanPieces then some 'ṣ' else none

def sakanForms (r : String) : List String :=
  (B047.derive B047.usual (B047.simple r) .sakan).toList.flatMap fun s =>
    nomA s ++ B065.stems (B065.markedOrGaura (B047.clip s) sakanMarker)

-- coverage: 1.3.6 | sakan_material | The initial ṣ is retained as an indicator, separated from āka.
-- connects: Panini.Batch.B008 | Panini.Batch.B047 | sakan_material | Recover the independently supplied āka residue after both edge markers are lost.
theorem sakan_material :
    sakanMarker = some 'ṣ' ∧
    sakanPieces.flatMap B008.Piece.overt =
      [B008.oral .aa,.c (.stop .velar .voiceless),B008.oral .a] ∧
    B047.residue .sakan = "āka" := by decide

-- coverage: 3.2.155 | sakan_exact | Masculine nominative and feminine stem for all five simple bases, with exact rejection outside the list.
-- coverage: 4.1.41 | sakan_exact | The elided ṣ licenses ṅīṣ in all five feminine stems, giving ī after k including varākī.
-- connects: Panini.Batch.B047 | Panini.Batch.B065 | sakan_exact | The five selected agent stems feed the feminine rule after final-a removal.
-- connects: Panini.Batch.B008 | Panini.Batch.B065 | sakan_exact | Pass the actual recovered indicator to the feminine suffix selector.
theorem sakan_exact (r : String) :
    sakanForms r =
      if r ∈ ["jalp","bhikṣ","kuṭṭ","luṇṭ","vṛ"] then
        [B047.grade r true ++ "ākaḥ", B047.grade r true ++ "ākī"]
      else [] := by
  split
  · rename_i h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · rename_i h
    have no : B047.agentBase false (B047.simple r) .sakan = none := by
      simp [B047.agentBase,B047.bareIn,B047.simple,h]
    change ((B047.agentBase false (B047.simple r) .sakan).map _).toList.flatMap _ = []
    rw [no]
    rfl

/-! ## Recover the absence of a goal from the simple derivative -/

private theorem attain (rank : Nat → Nat) (xs : List Nat) (hp : 0 < B015.peak rank xs) :
    ∃ x ∈ xs, rank x = B015.peak rank xs := by
  induction xs with
  | nil => simp [B015.peak] at hp
  | cons x xs ih =>
    rw [B015.peak] at hp ⊢
    by_cases hx : B015.peak rank xs ≤ rank x
    · exact ⟨x,by simp,(Nat.max_eq_left hx).symm⟩
    · have ht := Nat.lt_of_not_ge hx
      obtain ⟨y,hy,he⟩ := ih (Nat.zero_lt_of_lt ht)
      exact ⟨y,List.mem_cons_of_mem _ hy,he.trans (Nat.max_eq_right (Nat.le_of_lt ht)).symm⟩

-- coverage: 1.4.49 | simple_iff | Even one positively ranked goal among finitely many affected participants yields a maximal object and blocks the simple motion reading.
-- coverage: 1.4.50 | simple_iff | A reached destination without positive rank independently excludes the objectless interpretation.
-- connects: Panini.Batch.B015 | Panini.Derivation.AgentNoun | simple_iff | From the simple derivative infer exact restrictions on every supplied goal and effect, including ties in an arbitrary finite list.
theorem simple_iff (c : Context) (w : Walk) (f : B015.Pursuit) :
    w.plain ∈ going c w f none ↔ B048.characteristicAgent c = true ∧
      ∀ x ∈ f.affected, f.wish f.actor x = 0 ∧ f.effect x ≠ .reached := by
  rw [(object_boundary c w f .crooked).1]
  apply and_congr_right
  intro _
  constructor
  · intro absent
    have bound : B015.peak (f.wish f.actor) f.affected ≤ 0 := by
      apply Nat.le_of_not_gt
      intro pos
      obtain ⟨x,hx,he⟩ := attain _ _ pos
      apply absent
      refine ⟨x,(B015.intended_object .go f x (he.symm ▸ pos)).2 ⟨hx,?_⟩⟩
      exact (B015.peak_le _ _ _).mp (Nat.le_of_eq he.symm)
    intro x hx
    have hz := Nat.eq_zero_of_le_zero ((B015.peak_le _ _ _).mp bound x hx)
    refine ⟨hz,fun he => absent ⟨x,?_⟩⟩
    exact (B015.unintended_object .go f x hz).mpr ⟨hx,he⟩
  · rintro hall ⟨x,hx⟩
    by_cases hz : f.wish f.actor x = 0
    · have hd := (B015.unintended_object .go f x hz).mp hx
      exact (hall x hd.1).2 hd.2
    · have hd := (B015.intended_object .go f x (Nat.pos_of_ne_zero hz)).mp hx
      exact hz (hall x hd.1).1

example :
    inferObjects .dram "dandramaṇaḥ" = [false,true] ∧
    inferObjects .kram "kramaṇaḥ" = [false] ∧
    inferObjects .kram "caṅkramyaṇaḥ" = [] ∧
    sakanForms "jap" = [] ∧ sakanForms "vṛ" = ["varākaḥ","varākī"] := by
  rw [infer_objects,infer_objects,infer_objects,sakan_exact,sakan_exact]
  decide

end Panini.Derivation.DispositionVerbs
