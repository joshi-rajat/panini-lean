import Panini.Grammar.Personal
import Panini.Batch.B013
import Panini.Batch.B015
import Panini.Batch.B032
import Panini.Batch.B033
import Panini.Batch.B034
import Panini.Batch.B063
import Panini.Batch.B166
import Panini.Batch.B167
import Panini.Batch.B005
import Panini.Batch.B186

/-!
# Agentive ending series and their consequences

Readings follow the Kāśikā on 1.3.74, 77 and 84–93
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/

Ordinary kartari readings only. No extensions by vārttikas or resolution
of other competing prescriptions. We take the senses, group membership
and exclusions of B012. A patient need not be overt. For causatives the
original frame is separate from the causer and from the new kārakas.
Benefit is the intended destination of the principal result.

The two series are listed parasmai first throughout. Two proof paths may
have the same audible ending. In particular no pada is deduced from
spelling. The comparisons below use finite personal endings, aorist
substitutes and augmented suffix beginnings at their own stages.
-/

namespace Panini.Derivation.VoiceRestrictions

open Panini.Batch Panini.Grammar
open B012 (Pada Fruit CRoot Preverb Frame DyutAdi)
open B012.Pada

inductive Setting where
  | present | aorist | future | conditional | desiderative | periphrastic
  deriving DecidableEq, Repr

def ordinary : Setting → Option B012.Environment
  | .present => some .present
  | .aorist => some .aorist
  | .future => some .future
  | .conditional => some .condition
  | .desiderative => some .desiderative
  | .periphrastic => none

def from13 : B013.Family → Pada
  | .atmanepada => .atmane
  | .parasmaipada => .parasmai

inductive Analysis where
  | cessation (patient : Option Nat)
  | cause (root : CRoot) (pre : Preverb) (prior : Frame) (fruit : Fruit)
  | state (suffix : B012.NominalSuffix)
  | group (root : DyutAdi) (setting : Setting)

/-- A single interface for the four environments. For the luṭ control
outside kṛp retain the ordinary middle of dyutādi. -/
def padas : Analysis → List Pada
  | .cessation patient =>
    let v := if patient.isSome then B012.Valency.transitive else .intransitive
    B012.choices (.simple (.ram v) .upa) .other
  | .cause r p x f => B012.choices (.nic r p x) f
  | .state a => B012.choices (.nominal a) .other
  | .group r e =>
    match ordinary e with
    | some env => B012.choices (.dyut r env) .other
    | none => if r = .krp then (B013.klpFamilies true .lut).reverse.map from13
              else [.atmane]

/-- A desiderative base may receive a personal ending. A future,
conditional or aorist has already committed to another lakāra. -/
def eligible : Analysis → Bool
  | .group _ .present | .group _ .desiderative => true
  | .group _ _ => false
  | _ => true

/-- Evaluate a laṭ or loṭ continuation, before stem junction rules. -/
def endings (a : Analysis) (m : Personal.Mood) (slot : Personal.Agreement) :=
  if eligible a then (padas a).map (fun p => Personal.suffix m slot (Personal.from12 p))
  else []

theorem ending_iff (a : Analysis) (m : Personal.Mood) (slot : Personal.Agreement)
    (p : Pada) :
    Personal.suffix m slot (Personal.from12 p) ∈ endings a m slot ↔
      eligible a = true ∧ p ∈ padas a := by
  have he (q : Pada) : Personal.suffix m slot (Personal.from12 q) =
      Personal.suffix m slot (Personal.from12 p) ↔ q = p := by
    cases p <;> cases q <;> simp [Personal.from12, Personal.series_separated,
      Ne.symm (Personal.series_separated m slot)]
  cases h : eligible a <;> simp [endings, h, he]

-- coverage: 1.3.84 | cessation | A patient of upa-ram excludes the middle even when there is no overt noun.
-- coverage: 1.3.85 | cessation | Only the absence of a patient gives two personal endings for upa-ram.
-- connects: Panini.Grammar.Personal | Panini.Batch.B012 | cessation | Recover both the pada evidence and the full ending lists for ordinary agentive upa-ram, conditional on a controller.
theorem cessation (m : Personal.Mood) (agent : Personal.Party)
    (patient : Option Personal.Party) (assoc : Option B018.Associate)
    (slot : Personal.Agreement) (h : Personal.controller agent assoc = some slot) :
    let q : Personal.Request := ⟨.upaRam,agent,patient,assoc,.agent⟩
    let a := Analysis.cessation (patient.map Personal.Party.id)
    (Personal.agentEvidence m q).padas = (padas a).map Personal.from12 ∧
    Personal.texts m q = endings a m slot ∧
    (Personal.texts m q).length = (if patient.isSome then 1 else 2) := by
  have plan : Personal.plan m ⟨.upaRam,agent,patient,assoc,.agent⟩ =
      some ⟨slot, Personal.agentEvidence m ⟨.upaRam,agent,patient,assoc,.agent⟩⟩ := by
    rw [Personal.plan_eq]
    simp [h]
  dsimp only
  unfold Personal.texts Personal.derive
  rw [plan]
  cases patient <;> exact ⟨rfl,rfl,rfl⟩

/-!
## Which causatives escape the parasmai restriction?

A protected root cancels the semantic or argument-frame override.
The eight individually listed roots have a separate positive rule.
No claim of syntactic availability is made for arbitrary combinations
of the following input features.
-/

def restricted (r : CRoot) (p : Preverb) (x : Frame) : Bool :=
  B012.enumerated r ||
    (!B012.protectedRoot r p &&
     (B012.sense r != .other ||
       (!x.priorNic && x.object.isNone && x.subject != .thing)))

theorem cause_eq (r : CRoot) (p : Preverb) (x : Frame) (f : Fruit) :
    padas (.cause r p x f) =
      if restricted r p x then [parasmai] else B012.byFruit f := by
  change B012.realize (B012.causalBasis r p x) f = _
  unfold B012.causalBasis restricted B012.frameTrigger
  cases B012.enumerated r <;> cases B012.protectedRoot r p <;>
    cases (B012.sense r != .other || (!x.priorNic && x.object.isNone && x.subject != .thing)) <;> rfl

-- coverage: 1.3.86 | cause_middle_iff | Each of B012's eight listed roots bars the middle even outside the two general restrictions.
-- coverage: 1.3.87 | cause_middle_iff | The ingestion and shaking readings bar the middle except when specifically protected.
-- coverage: 1.3.88 | cause_middle_iff | The third restriction needs an original non-ṇic, intransitive event and a sentient actor.
-- coverage: 1.3.89 | cause_middle_iff | The protected root and prefix pairs restore access to the middle only with causer benefit.
-- connects: Panini.Batch.B012 | Panini.Grammar.Personal | cause_middle_iff | Characterize the presence of the middle ending text in every supported personal slot.
theorem cause_middle_iff (r : CRoot) (p : Preverb) (x : Frame) (f : Fruit)
    (m : Personal.Mood) (slot : Personal.Agreement) :
    Personal.suffix m slot (Personal.from12 .atmane) ∈ endings (.cause r p x f) m slot ↔
      f ≠ .other ∧ B012.enumerated r = false ∧
      (B012.protectedRoot r p = true ∨
       (B012.sense r = .other ∧
        (x.priorNic = true ∨ x.object ≠ none ∨ x.subject = .thing))) := by
  rw [ending_iff _ _ _ .atmane, cause_eq]
  simp only [eligible, true_and]
  have outcome : (atmane ∈
      (if restricted r p x then [parasmai] else B012.byFruit f)) ↔
      f ≠ .other ∧ restricted r p x = false := by
    cases f <;> cases restricted r p x <;> decide
  rw [outcome]
  unfold restricted
  cases B012.protectedRoot r p <;> cases x.priorNic <;> cases x.object <;> simp

theorem cause_two_iff (r : CRoot) (p : Preverb) (x : Frame) (f : Fruit)
    (m : Personal.Mood) (slot : Personal.Agreement) :
    (endings (.cause r p x f) m slot).length = 2 ↔
      f = .byWord ∧ restricted r p x = false := by
  rw [endings, if_pos (by rfl), List.length_map, cause_eq]
  cases f <;> cases restricted r p x <;> decide

/-- Under an actual semantic or frame trigger, precisely the listed
exceptions recover the ordinary three-way response to benefit. -/
-- coverage: 1.3.89 | restored_iff | Resolve the six unqualified entries and three specific prefix-root pairs under an active general restriction.
theorem restored_iff (r : CRoot) (p : Preverb) (x : Frame)
    (trigger : (B012.sense r != .other || B012.frameTrigger x) = true) :
    (∀ f, padas (.cause r p x f) = B012.byFruit f) ↔
      r ∈ [CRoot.paa,.dam,.ruc,.nrt,.vad,.vas] ∨
      ((r = .yam ∨ r = .yas) ∧ p = .aa) ∨ (r = .muh ∧ p = .pari) := by
  have he : (∀ f, padas (.cause r p x f) = B012.byFruit f) ↔ restricted r p x = false := by
    constructor
    · intro h
      specialize h .agent
      rw [cause_eq] at h
      cases hx : restricted r p x <;> rw [hx] at h
      contradiction
    · intro h f
      rw [cause_eq,h]
      rfl
  rw [he]
  unfold B012.frameTrigger at trigger
  rw [restricted, trigger]
  cases r <;> simp [B012.enumerated, B012.protectedRoot] <;> cases p <;> decide


/-!
The overlap with the simple readings of 1.4.52–53. Take transitive
budh 'understand', bhuj 'eat', kṛ and pac, and intransitive ās and śī.
Keep object identity in the scene. For the frame test only the presence
of the object matters, so we take things as the objects in this sample.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.52.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.53.htm
-/

inductive Verb where
  | budh | eat | sit | lie | make | cook
  deriving DecidableEq, Repr

def Verb.root : Verb → CRoot
  | .budh => .budh | .eat => .bhuj | .sit => .aas | .lie => .shii
  | .make => .kr | .cook => .pac

def Verb.simple : Verb → B015.SimpleVerb
  | .budh => .budh | .eat => .bhuj | .sit => .sit | .lie => .lie
  | .make => .kr | .cook => .pac

def Verb.intransitive (v : Verb) := decide (v = .sit ∨ v = .lie)

structure Prompt where
  before : B015.Scene
  causer : Nat
  actor : Nat
  subject : B012.Participant
  benefit : Personal.Benefit

def Prompt.fruit (q : Prompt) : Fruit :=
  match q.benefit with
  | .intended x => if x = q.causer then .agent else .other
  | .explicitSelf => .byWord

def Prompt.frame (q : Prompt) : Frame :=
  ⟨q.subject, q.before.objects.head?.map (fun _ => .thing), false⟩

def Prompt.valid (q : Prompt) (v : Verb) : Prop :=
  q.before.objects.isEmpty = v.intransitive ∧ q.causer ≠ q.actor ∧
  q.actor ∈ q.before.participants ∧ ∀ y, (y,q.actor) ∉ q.before.controls

def roleReadings (q : Prompt) (v : Verb) : List (List B015.Role × Pada) :=
  if q.before.objects.isEmpty = v.intransitive then
    (B015.causative q.before v.simple q.causer q.actor q.actor).flatMap fun roles =>
      (padas (.cause v.root .bare q.frame q.fruit)).map (roles, ·)
  else []

def actorRoles : Verb → List (List B015.Role)
  | .make => [[.kartr],[.karman]]
  | .cook => [[.kartr]]
  | _ => [[.karman]]

-- coverage: 1.4.52 | prompt_paths | For budh, eating, sitting and lying the original independent actor is reassigned to karman.
-- coverage: 1.4.53 | prompt_paths | For transitive kṛ the two assignments of the actor both preserve the original frame for voice selection.
-- connects: Panini.Batch.B015 | Panini.Batch.B012 | prompt_paths | Compare pre-causative valency and the base agent with the surviving combinations of kārakas and ending series.
theorem prompt_paths (q : Prompt) (v : Verb) :
    (roleReadings q v ≠ [] ↔ q.valid v) ∧
    (q.valid v → roleReadings q v = (actorRoles v).flatMap (fun rs =>
      (padas (.cause v.root .bare q.frame q.fruit)).map (rs, ·))) := by
  have nonempty : padas (.cause v.root .bare q.frame q.fruit) ≠ [] := by
    rw [cause_eq]
    cases restricted v.root .bare q.frame <;> cases q.fruit <;> decide
  have eqv : q.valid v ↔ q.before.objects.isEmpty = v.intransitive ∧
      q.causer ≠ q.actor ∧ B015.baseAgent q.before q.actor = some .kartr := by
    rw [B015.independent_agent, Prompt.valid]
  by_cases h : q.valid v
  · obtain ⟨val,ne,ind⟩ := eqv.mp h
    have hr : B015.causative q.before v.simple q.causer q.actor q.actor = actorRoles v := by
      simp only [B015.causative, if_pos (And.intro ne ind), if_neg (Ne.symm ne),
        if_pos (rfl : q.actor = q.actor)]
      cases v <;> rfl
    rw [roleReadings, if_pos val, hr]
    refine ⟨iff_of_true ?_ h, fun _ => rfl⟩
    cases v <;> simp [actorRoles] at nonempty ⊢ <;> exact nonempty
  · have hn : roleReadings q v = [] := by
      rw [eqv] at h
      unfold roleReadings
      split
      · rename_i hv
        simp [B015.causative, show ¬(q.causer ≠ q.actor ∧
          B015.baseAgent q.before q.actor = some .kartr) from fun e => h ⟨hv,e⟩]
      · rfl
    simp [h,hn]

/-- For the sitting example the new object cannot be used to infer
that the simple verb was transitive. This would reverse the prediction. -/
-- coverage: 1.3.88 | original_frame | On causativizing sentient intransitive ās for the causer's benefit, the causee becomes karman but only parasmai survives.
-- connects: Panini.Batch.B015 | Panini.Batch.B012 | original_frame | Reusing the reassigned role for pre-causative valency would wrongly produce a middle ending.
theorem original_frame (q : Prompt) (h : q.valid .sit)
    (ha : q.subject = .person) (hf : q.benefit = .intended q.causer) :
    roleReadings q .sit = [([.karman],parasmai)] ∧
    padas (.cause .aas .bare ⟨.person,some .person,false⟩ q.fruit) = [atmane] := by
  have he := h.1
  simp [Verb.intransitive] at he
  rw [(prompt_paths q _).2 h]
  simp only [Prompt.frame, he, ha, Prompt.fruit, hf, if_true]
  exact ⟨rfl,rfl⟩

theorem prompt_controls :
    let q : Prompt := ⟨⟨[2],[],[3],[]⟩,1,2,.person,.explicitSelf⟩
    roleReadings q .make =
      [([.kartr],parasmai),([.kartr],atmane),([.karman],parasmai),([.karman],atmane)] ∧
    roleReadings q .eat = [([.karman],parasmai)] ∧
    roleReadings q .sit = [] ∧
    roleReadings {q with causer := 2} .make = [] ∧
    roleReadings {q with benefit := .intended 2} .cook = [([.kartr],parasmai)] ∧
    roleReadings {q with benefit := .intended 1} .cook = [([.kartr],atmane)] := by decide


/-!
## State change

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.13.htm

B012.kyash and B032.kyas denote the same kyaṣ suffix here. Each
output retains the source stem and the actual mood/slot ending.
The analytic alternative of B032.become has no derived verb at this
boundary, so only its synthetic branches are passed on.
-/

def stateEndings (b : B032.StateBase) (prior now cvi : Bool)
    (m : Personal.Mood) (slot : Personal.Agreement) : List (String × String) :=
  (B032.become b prior now cvi).flatMap fun
    | some (s,.kyas) => (endings (.state .kyash) m slot).map (s, ·)
    | some (s,.kyan) => (endings (.state .kyang) m slot).map (s, ·)
    | _ => []

def takesKyas : B032.StateBase → Bool
  | .plain s => s == "lohita"
  | .dac _ => true

-- coverage: 1.3.90 | state_two_iff | Only the licensed kyaṣ branch supplies both series among B032 state changes.
-- coverage: 3.1.13 | state_two_iff | The two endings require lohita or an already formed ḍāc base, a new property, and no cvi.
-- connects: Panini.Batch.B032 | Panini.Batch.B012 | state_two_iff | Compare the kyaṅ controls with the kyaṣ readings by applying actual suffix licenses to the choice of pada.
-- connects: Panini.Batch.B032 | Panini.Grammar.Personal | state_two_iff | For any personal coordinates the two synthetic state-change endings have different text.
theorem state_two_iff (b : B032.StateBase) (prior now cvi : Bool)
    (m : Personal.Mood) (slot : Personal.Agreement) :
    let xs := stateEndings b prior now cvi m slot
    xs.Nodup ∧ (xs.length = 2 ↔ takesKyas b ∧ prior = false ∧ now = true ∧ cvi = false) := by
  have disjoint : "lohita" ∉ B032.bhrsaSample := by decide
  have diff := Ne.symm (Personal.series_separated m slot)
  dsimp only
  unfold stateEndings B032.become
  by_cases h : prior = false ∧ now = true ∧ cvi = false
  · rw [if_pos h]
    cases b with
    | plain s =>
      by_cases hs : s = "lohita"
      · subst s
        simp [disjoint, B032.optional, endings, eligible, padas, B012.choices, B012.basis, B012.realize,
          Personal.from12, takesKyas, h, diff]
      · by_cases hm : s ∈ B032.bhrsaSample <;>
          simp [hm, hs, B032.optional, endings, eligible, padas, B012.choices, B012.basis,
            B012.realize, Personal.from12, takesKyas]
    | dac s =>
      simp [B032.optional, endings, eligible, padas, B012.choices, B012.basis, B012.realize,
        Personal.from12, takesKyas, h, diff]
  · simp only [if_neg h, h, and_false]
    exact ⟨by simp [B032.optional], by simp [B032.optional]⟩

theorem state_controls :
    let slot : Personal.Agreement := ⟨.prathama,.eka⟩
    stateEndings (.plain "lohita") false true false .lat slot =
      [("lohita","ti"),("lohita","te")] ∧
    stateEndings (.plain "bṛhat") false true false .lat slot = [("bṛha","te")] ∧
    stateEndings (.dac "paṭapaṭa") false true true .lat slot = [] := by decide

/-!
## Aorist substitution and the vṛt subgroup

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.55.htm
B012 calls the fifth root kṛp and B013 uses kḷp. Both refer here to
the same unprefixed root of capability, before and after the liquid
change. No argument is made from orthographic likeness alone.
-/

def setting : B013.KlpContext → Setting
  | .lut => .periphrastic | .lrt => .future | .lrn => .conditional
  | .desiderative => .desiderative | .lat => .present

def takesSyaSan : Setting → Bool
  | .future | .conditional | .desiderative => true
  | _ => false

def extra (r : DyutAdi) (e : Setting) :=
  e == .aorist || (B012.vrtAdi r && takesSyaSan e) || (r == .krp && e == .periphrastic)

-- coverage: 1.3.91 | group_eq | All B012 dyutādi readings have both options at luṅ.
-- coverage: 1.3.92 | group_eq | The five vṛtādi members acquire parasmai before sya and san.
-- coverage: 1.3.93 | group_eq | Only the last of the five adds the same option in luṭ.
-- connects: Panini.Batch.B012 | Panini.Batch.B013 | group_eq | A single truth condition controls the three nested options and the present control.
theorem group_eq (r : DyutAdi) (e : Setting) :
    padas (.group r e) = if extra r e then [parasmai,atmane] else [atmane] := by
  cases e <;> cases r <;> decide

-- connects: Panini.Batch.B012 | Panini.Batch.B013 | klp_overlap | Reverse the presentation order to recover exactly the B013 families including both sya environments and san.
theorem klp_overlap (e : B013.KlpContext) :
    padas (.group .krp (setting e)) = (B013.klpFamilies true e).reverse.map from13 := by
  cases e <;> decide

def third : B018.Vacana → Pada → B034.Ending
  | .eka,.parasmai => .tip | .dvi,.parasmai => .tas | .bahu,.parasmai => .jhi
  | .eka,.atmane => .ta | .dvi,.atmane => .atam | .bahu,.atmane => .jha

def dyutAorist (n : B018.Vacana) : List (Pada × B034.Substitute) :=
  (padas (.group .dyut .aorist)).flatMap fun d =>
    (B034.choices .dyut .ordinary (third n d)).map (d, ·)

-- coverage: 1.3.91 | dyut_correspondence | In luṅ dyut admits both series, while the present retains the middle.
-- coverage: 3.1.55 | dyut_correspondence | The two series force distinct cli replacements for dyut throughout the third person.
-- connects: Panini.Batch.B012 | Panini.Batch.B034 | dyut_correspondence | Two matched pairs survive, excluding both crossed combinations.
theorem dyut_correspondence (n : B018.Vacana) :
    dyutAorist n = [(parasmai,.ang),(atmane,.sic)] ∧
    padas (.group .dyut .present) = [atmane] := by
  cases n <;> decide


/-!
## Does the pada determine iṭ?

Assume ordinary unprefixed vṛt, vṛdh, śṛdh, syand and kṛp, with a
personal ending present in the same word. Supply san directly on the
desiderative reading. For the other three settings use B033 to select
sya or tās. B167 gives the special negative licenses. A missing decision
leaves the general rule and the ū-marker option available. We use the
reading allowing both iṭ paths for the two ū-marked roots in the middle,
including the unaugmented middle in addition to Kāśikā's seṭ examples.
We test only actual presence before subsequent length or sandhi changes.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.33.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.114.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.44.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.59.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.60.htm
https://www.ashtadhyayi.com/sutraani/sk2348
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/aShTAdhyAyI-vRttayaH/bhAShA-vRttiH/04/
-/

inductive Root where
  | vrt | vrdh | shrdh | syand | krp
  deriving DecidableEq, Repr

def Root.member : Root → DyutAdi
  | .vrt => .vrt | .vrdh => .vrdh | .shrdh => .shrdh | .syand => .syand | .krp => .krp

def Root.slp : Root → String
  | .vrt => "vft" | .vrdh => "vfD" | .shrdh => "SfD" | .syand => "syand" | .krp => "kfp"

def Root.lexeme : Root → B167.Root
  | .vrt => { form := ⟨[.v],.shortR,[.t]⟩, mark := .shortU }
  | .vrdh => { form := ⟨[.v],.shortR,[.dh]⟩, mark := .shortU }
  | .shrdh => { form := ⟨[.«ś»],.shortR,[.dh]⟩, mark := .shortU }
  | .syand => { form := B167.syand, mark := .longU }
  | .krp => { form := B167.klp, mark := .longU }

inductive Window where
  | lrt | lrn | lut | san
  deriving DecidableEq, Repr

def Window.env : Window → Setting
  | .lrt => .future | .lrn => .conditional | .lut => .periphrastic | .san => .desiderative

inductive Suffix where
  | sya | tas | san
  deriving DecidableEq, Repr

def selected (r : Root) (f : Window) : Option Suffix :=
  if f = .san then some .san
  else
    let l := if f = .lrt then B033.Lakara.lfT else if f = .lrn then .lfN else .luT
    match B033.future (B033.root r.slp) l with
    | some (.add _ .sya) => some .sya
    | some (.add _ .tAsi) => some .tas
    | _ => none

def Suffix.site (a : Suffix) (d : Pada) : B167.Site :=
  let p := if d = .parasmai then B167.Pada.parasmai else .atmane
  match a with
  | .sya => .sInitial .sya p
  | .san => .sInitial .san p
  | .tas => .tas p

def Suffix.first (a : Suffix) : Sound := if a = .tas then .t else .s

def Suffix.citation : Suffix → String
  | .sya => "sya" | .tas => "tāsi" | .san => "san"

def Suffix.defaultIt (a : Suffix) : B166.Augment :=
  let marks := match a with
    | .sya => []
    | .tas => ['i']
    | .san => ['n']
  let k := if .ardhadhatuka ∈ B063.classes .ordinary (.otherVerbal a.citation marks)
    then B166.SuffixClass.ardha else .sarva
  B166.usualIt k [if a.first = .s then "s" else "t"]

def license (r : Root) (a : Suffix) (d : Pada) : B167.License :=
  if a.defaultIt = .zero then .blocked
  else (B167.choose r.lexeme (a.site d)).getD
    (if r.lexeme.mark = .longU then .optional else .required)

def branches (r : Root) (f : Window) : List (Pada × List Sound) :=
  (selected r f).toList.flatMap fun a =>
    (padas (.group r.member f.env)).flatMap fun d =>
      (B167.attach (some (license r a d)) [a.first]).map (d, ·)

-- coverage: 3.1.33 | chosen | The two sya settings and the tās setting differ at the selected verbal suffix.
-- coverage: 3.4.114 | chosen | Each of the three non-śit verbal affixes reaches the ārdhadhātuka branch.
-- coverage: 7.2.35 | chosen | All three onsets receive default iṭ before the specific prohibition or option.
-- connects: Panini.Batch.B033 | Panini.Batch.B063 | chosen | The future formation and the analysed san feed the verbal affix classifier.
-- connects: Panini.Batch.B063 | Panini.Batch.B166 | chosen | Pass the selected non-śit suffix class to the ordinary val-onset iṭ test.
theorem chosen (r : Root) (f : Window) :
    selected r f = some (match f with
      | .san => .san | .lut => .tas | .lrt | .lrn => .sya) ∧
    (selected r f).map Suffix.defaultIt = some .i := by
  cases f <;> exact ⟨rfl,rfl⟩

-- coverage: 7.2.59 | paths_iff | For the four vṛt roots parasmai excludes iṭ in sya and san, with no corresponding option to select parasmai in luṭ.
-- coverage: 7.2.60 | paths_iff | For kṛp the prohibition on the parasmai path extends to tās.
-- coverage: 7.2.44 | paths_iff | The ū-marked optionality survives for syand and kṛp on the middle paths in this reading.
-- connects: Panini.Batch.B012 | Panini.Batch.B167 | paths_iff | Resolve iṭ only after the ending series is licensed, excluding the unavailable series in luṭ.
-- connects: Panini.Batch.B013 | Panini.Batch.B167 | paths_iff | In luṭ kḷp alone also has a parasmai path and this path never carries iṭ.
theorem paths_iff (r : Root) (f : Window) (d : Pada) (w : List Sound) :
    let initial : Sound := if f = .lut then .t else .s
    (d,w) ∈ branches r f ↔
      (d = .parasmai ∧ (f ≠ .lut ∨ r = .krp) ∧ w = [initial]) ∨
      (d = .atmane ∧ (w = [.i,initial] ∨ ((r = .syand ∨ r = .krp) ∧ w = [initial]))) := by
  intro initial
  have shape : branches r f =
      (if f ≠ .lut ∨ r = .krp then [(parasmai,[initial])] else []) ++
      (if r = .syand ∨ r = .krp then [(atmane,[initial])] else []) ++
      [(atmane,[.i,initial])] := by
    unfold initial
    cases r <;> cases f <;> decide
  rw [shape]
  cases d <;> split <;> split <;> simp_all [or_comm]


/-- The common front is not enough to recover the series when an ū
marker offers an unaugmented middle alongside an active path. -/
-- connects: Panini.Batch.B012 | Panini.Batch.B167 | ambiguous_front | Determine exactly when the same suffix beginning can belong to two ending series.
theorem ambiguous_front (r : Root) (f : Window) :
    (∃ w, (parasmai,w) ∈ branches r f ∧ (atmane,w) ∈ branches r f) ↔
      r = .krp ∨ (r = .syand ∧ f ≠ .lut) := by
  simp only [paths_iff]
  cases r <;> cases f <;> simp

/-!
## Consequences for the san grade

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.10.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.18.htm

Before reduplication and contact changes, pass only the selected san
front to the B005 kit decision. The three short ṛ nuclei and underlying
kṛp receive an ordinary guṇa request. The a of syand is outside that
request. The lexical identifier kḷp in B167 identifies the same root
whose earlier spelling is kṛp. Lateralization acts on the graded or
ungraded root, without a claim about changes to the reduplicant.
-/

def Root.base (r : Root) : B005.Root :=
  let s := r.lexeme.form
  ⟨s.onset, if s.nucleus = .a then .a else .«ṛ», s.coda⟩

def sanGrade (r : Root) (front : Sound) : List (List Sound) :=
  let base := r.base
  if base.vowel = .a then [base.onset ++ [base.vowel.base] ++ base.coda]
  else B005.gradeStems base (B005.san base front)

def rootOutputs (r : Root) (w : List Sound) : List B186.Form :=
  match w with
  | [] => []
  | first :: _ =>
    (sanGrade r first).flatMap fun xs =>
      B186.liquids (if r = .krp then .krp else .other)
        (xs.map B186.Phone.basic) (.derivative (w.map B186.Phone.basic))

def desiderative (r : Root) : List (Pada × B186.Form) :=
  (branches r .san).flatMap fun (d,w) => (rootOutputs r w).map (d, ·)

-- coverage: 1.2.10 | san_kit_iff | For these closed bases the s path gives kit precisely outside syand, while iṭ suppresses this attribution.
-- connects: Panini.Batch.B167 | Panini.Batch.B005 | san_kit_iff | Test the true first sound of san on every licensed iṭ path.
theorem san_kit_iff (r : Root) (d : Pada) (first : Sound) (tail : List Sound)
    (h : (d,first :: tail) ∈ branches r .san) :
    B005.san r.base first = .kit ↔ r ≠ .syand ∧ first = .s := by
  have hf : first = .s ∨ first = .i := by
    have he := (paths_iff r .san d _).mp h
    rcases he with ⟨_,_,eq⟩ | ⟨_,eq | ⟨_,eq⟩⟩
    · exact .inl (List.cons.inj eq).1
    · exact .inr (List.cons.inj eq).1
    · exact .inl (List.cons.inj eq).1
  rcases hf with rfl | rfl <;> cases r <;> decide

-- coverage: 8.2.18 | lateral_grades | On kṛp, both the ungraded ṛ and the r of guṇa ar undergo the appropriate lateral substitution.
-- connects: Panini.Batch.B005 | Panini.Batch.B186 | lateral_grades | Pre-contact san grades feed the two liquid changes on the capability root.
-- connects: Panini.Batch.B013 | Panini.Batch.B167 | lateral_grades | The iṭ option preserves two middle outcomes while the parasmai branch has only the ungraded root.
theorem lateral_grades :
    let weak := [Sound.k,.«ḷ»,.p].map B186.Phone.basic
    let strong := [Sound.k,.a,.l,.p].map B186.Phone.basic
    desiderative .krp = [(parasmai,weak),(atmane,weak),(atmane,strong)] ∧
    (parasmai,strong) ∉ desiderative .krp := by decide

/-- Exactly the ātmane branches of syand converge here. Their
suffix beginnings remain different even though the root is the same. -/
-- connects: Panini.Batch.B167 | Panini.Batch.B005 | san_collision | Characterize the single root where forgetting iṭ merges two traces of the same pada.
theorem san_collision (r : Root) :
    (desiderative r).length = (branches r .san).length ∧
    ((desiderative r).Nodup ↔ r ≠ .syand) ∧
    (branches r .san).Nodup := by
  cases r <;> decide

theorem vrt_pair :
    desiderative .vrt =
      [(parasmai,[Sound.v,.«ṛ»,.t].map B186.Phone.basic),
       (atmane,[Sound.v,.a,.r,.t].map B186.Phone.basic)] ∧
    branches .vrt .lut = [(atmane,[.i,.t])] ∧
    branches .krp .lut = [(parasmai,[.t]),(atmane,[.t]),(atmane,[.i,.t])] := by decide

end Panini.Derivation.VoiceRestrictions
