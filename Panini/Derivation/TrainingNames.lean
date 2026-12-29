import Panini.Derivation.Register
import Panini.Grammar.Paradigm
import Panini.Batch.B092
import Panini.Batch.B148

/-!
# Skill, suitability and the two same-member designations, 4.4.98–109

Use already interpreted conventional names and a supplied case of the
source in the paraphrase. Skill and suitability are grouped as *fit*.
For pratijana and sarvajana follow the Nyāsa on 99, where the intended
fitness is benefit. Their special khañ blocks the ordinary beneficiary
analysis. Compare two other foods under the dative construction in
5.1.2, 4, 5, and compare pathin in the ablative of 4.4.92.

The ordinary and Vedic contrast is sampled only on sabhā. For pariṣad
we adopt the Kāśikā's divided reading. Add apūpa from its guḍādi list
to the B093 sample. For tīrtha and udara the input is a second member,
not a precomputed compound. Assume a y-derivative is intended. The sa
change is made before the affix is fixed, with the unchanged lexical
identity available to 107. The two outcomes in 108–109 retain B093's
accent contrast as a tag. Inflection is ordinary masculine or neuter
short-a nominative at pause, without any additional Vedic phonology.
The inverse is restricted to the stated inventory. An excluded reading
makes no general claim about other derivations in Sanskrit.

* Kāśikā on 4.4.92, 98–109, https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/चतुर्थः_पादः
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.98.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.99.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.103.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.107.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.109.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.87.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.88.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.4.htm
-/

namespace Panini.Derivation.TrainingNames

open Panini.Batch Panini.Grammar
open B092 (Case)

inductive Base where
  | saman | karman | sarana | pratijana | sarvajana | samyuga
  | bhakta | parisad | katha | vikatha | guda | kulmasa | saktu | apupa
  | pathin | atithi | vasati | svapati | sabha | tirtha | udara
  deriving DecidableEq, Repr

def Base.slp : Base → String
  | .saman => "sAman"
  | .karman => "karman"
  | .sarana => "SaraRa"
  | .pratijana => "pratijana"
  | .sarvajana => "sarvajana"
  | .samyuga => "saMyuga"
  | .bhakta => "Bakta"
  | .parisad => "parizad"
  | .katha => "kaTA"
  | .vikatha => "vikaTA"
  | .guda => "guqa"
  | .kulmasa => "kulmAza"
  | .saktu => "saktu"
  | .apupa => "apUpa"
  | .pathin => "paTin"
  | .atithi => "atiTi"
  | .vasati => "vasati"
  | .svapati => "svapati"
  | .sabha => "saBA"
  | .tirtha => "tIrTa"
  | .udara => "udara"

/-- Only the input and derived alphabet of this fragment. -/
def iast (xs : List Char) : String :=
  String.mk (xs.flatMap fun
    | 'A' => ['ā'] | 'I' => ['ī'] | 'U' => ['ū'] | 'E' => ['a','i'] | 'O' => ['a','u']
    | 'B' => ['b','h'] | 'T' => ['t','h'] | 'S' => ['ś'] | 'M' => ['ṃ']
    | 'R' => ['ṇ'] | 'z' => ['ṣ'] | 'q' => ['ḍ']
    | c => [c])

def Base.text (b : Base) := iast b.slp.toList

inductive Sense where
  | fit | vedicFit | benefit | conforms (physicalRoad : Bool)
  | resident (reading : B093.Tirtha) | sharedWomb
  deriving DecidableEq, Repr

inductive Suffix where
  | yat | ya | khanj | na | nya | thak | thanj | dhanj | dha | cha
  deriving DecidableEq, Repr

def early : B092.Suffix → Option Suffix
  | .yat => some .yat
  | .khanj => some .khanj
  | _ => none

def middle : B093.Affix → Option Suffix
  | .yat => some .yat
  | .ya => some .ya
  | .«ṇa» => some .na
  | .«ṇya» => some .nya
  | .«ṭhak» => some .thak
  | .«ṭhañ» => some .thanj
  | .«ḍhañ» => some .dhanj
  | .«ḍha» => some .dha
  | _ => none

def late : B095.Affix → Option Suffix
  | .yat => some .yat
  | .cha => some .cha
  | _ => none

structure Plan where
  base : String
  suffix : Suffix
  accent : B093.Accent := .unspecified
  deriving DecidableEq, Repr

def simple (b : Base) (xs : List Suffix) : List Plan :=
  xs.map fun a => {base := b.slp, suffix := a}

def annotated (slp key : String) (r : B093.Register) (s : B093.Sense) : List Plan :=
  (B093.derive r s key).filterMap fun f =>
    (middle f.affix).map fun a => ⟨slp, a, f.accent⟩

/-- Cover just the two left alternatives, in SLP1. Internal a + u
contributes a single o to each result, before 108 or 109 can apply. -/
def sameBases (b : Base) : List String :=
  (B148.samanaLeft .yDerivative b.text).flatMap fun l =>
    let left := String.mk (l.toList.map (fun c => if c = 'ā' then 'A' else c))
    match b with
    | .tirtha => [left ++ b.slp]
    | .udara => B127.realize (left.dropRight 1) (.internal .short)
        (.plain .u) (String.mk b.slp.toList.tail)
    | _ => []

def coResident (b : Base) (t : B093.Tirtha) : List Plan :=
  (sameBases b).flatMap fun w =>
    annotated w ("samāna" ++ b.text) .ordinary (.resident t)

def siblings (b : Base) : List Plan :=
  (sameBases b).flatMap fun w =>
    annotated w (iast w.toList) .ordinary .hasLain

def fit (b : Base) : List Plan :=
  let good := if b = .saman ∨ b = .samyuga then B092.Good.skilled else .suitable
  let common := (B092.suffixes b.text .loc (.good good)).filterMap early
  let special := annotated b.slp b.text .ordinary .suitable
  if b = .apupa then simple b [.thanj]
  else if special.isEmpty then simple b common else special

def ordinaryFood (b : Base) : Bool := b == .saktu || b == .apupa

def required (b : Base) : Sense → Case
  | .conforms _ => .abl
  | .benefit => if ordinaryFood b then .dat else .loc
  | _ => .loc

def proposed (b : Base) : Sense → List Plan
  | .fit => fit b
  | .vedicFit => if b = .sabha then annotated b.slp b.text .vedic .suitable else []
  | .benefit =>
    let specific := (B092.suffixes b.text .loc (.good .beneficial)).filterMap early
    if specific.isEmpty && ordinaryFood b then
      simple b ((B095.benefit .dative (.bare b.text)).filterMap late)
    else simple b specific
  | .conforms physical => simple b ((B092.suffixes b.text .abl (.adheres physical)).filterMap early)
  | .resident t => coResident b t
  | .sharedWomb => siblings b

def select (b : Base) (s : Sense) (c : Case) : List Plan :=
  if c = required b s then proposed b s else []

def readings : Base → List Sense
  | .pratijana | .sarvajana => [.benefit]
  | .saktu | .apupa => [.fit, .benefit]
  | .pathin => [.fit, .conforms false]
  | .sabha => [.fit, .vedicFit]
  | .tirtha => [.resident .teacher]
  | .udara => [.sharedWomb]
  | _ => [.fit]

private theorem proposalDomain (b : Base) (s : Sense) :
    proposed b s ≠ [] ↔ s ∈ readings b := by
  cases s with
  | conforms x => cases b <;> cases x <;> decide
  | resident t => cases b <;> cases t <;> decide
  | _ => cases b <;> decide

theorem licensed (b : Base) (s : Sense) (c : Case) :
    select b s c ≠ [] ↔ c = required b s ∧ s ∈ readings b := by
  by_cases h : c = required b s <;> simp [select, h, proposalDomain]

/-! ### Spell each allowed path

The suffix bodies below have had their markers removed. Use the original
stem final to decide between ik and k, then identify the bha contexts.
Sāman and karman keep an before y outside bhāva and karman meanings.
The latter exclusion concerns the *meaning of the suffix*, even though
the underlying noun itself can be karman. The n of this preserved an
is checked for ṇatva in its actual left context.
-/

def marker : Suffix → B170.Marker
  | .na | .nya => .nit
  | .thak => .kit
  | .thanj | .dhanj | .khanj => .nyit
  | _ => .plain

def residue : Suffix → List Char
  | .yat | .ya | .nya => ['y','a']
  | .na => ['a']
  | .thak | .thanj => ['W','a']
  | .dha | .dhanj => ['Q','a']
  | .khanj => ['K','a']
  | .cha => ['C','a']

def exponent (p : Plan) :=
  B173.thaSuffix p.base "" (B159.expandInitial (residue p.suffix))

def strong (p : Plan) :=
  B170.strengthen (.taddhita (marker p.suffix) false) p.base.toList

def retainAn (body : List Char) : List Char :=
  let kept := (B159.nBases (.a body) (.ya .other)).headD []
  kept.dropLast ++ [B197.inPada kept.dropLast]

def edit (xs ys : List Char) : List Char :=
  if ys.head?.any (fun c => c == 'y' || B158.vowel c) then
    match xs.reverse with
    | 'n' :: 'a' :: rest =>
        if ys.head? = some 'y' then retainAn rest.reverse else B159.cutTi xs
    | 'n' :: _ => B159.cutTi xs
    | _ => B158.aiEdit (.tad .other) (B158.uEdit (.tad .other) xs)
  else xs

def spell (p : Plan) : String :=
  iast (Register.join (edit (strong p) (exponent p)) (exponent p))

def stems (b : Base) (s : Sense) (c : Case) : List String :=
  (select b s c).map spell

def forms (b : Base) (s : Sense) (c : Case) (g : Paradigm.Gender) : List String :=
  (stems b s c).map fun w => Paradigm.form (w.dropRight 1) g .nom .sg

theorem formsLicensed (b : Base) (s : Sense) (c : Case) (g : Paradigm.Gender) :
    forms b s c g ≠ [] ↔ c = required b s ∧ s ∈ readings b := by
  simpa [forms, stems] using licensed b s c

-- coverage: 6.4.168 | preservedAn | Every represented an base keeps the vowel and nasal at the y-derivative step outside bhāva and karman.
-- connects: Panini.Batch.B159 | Panini.Batch.B197 | preservedAn | The retained nasal is evaluated at the entire preserved left segment.
theorem preservedAn (xs : List Char) :
    edit (xs ++ ['a','n']) ['y','a'] = xs ++ ['a', B197.inPada (xs ++ ['a'])] := by
  simp [edit, retainAn, B159.nBases, B159.NStem.sounds]

-- coverage: 7.3.50 | thaChoice | After any short a, the surviving ṭh of either ṭhak or ṭhañ expands to ik before the final deletion.
-- coverage: 7.3.51 | thaChoice | After any short u the same initial gives just k and that boundary does not trigger guṇa.
-- connects: Panini.Batch.B173 | Panini.Batch.B158 | thaChoice | Testing the original base final controls both the allomorph and the subsequent vowel operation.
theorem thaChoice (a : Suffix) (ha : a = .thak ∨ a = .thanj) (xs : List Char) :
    let aPlan : Plan := {base := String.mk (xs ++ ['a']), suffix := a}
    let uPlan : Plan := {base := String.mk (xs ++ ['u']), suffix := a}
    exponent aPlan = "ika".toList ∧ exponent uPlan = "ka".toList ∧
    edit (xs ++ ['a']) (exponent aPlan) = xs ∧
    edit (xs ++ ['u']) (exponent uPlan) = xs ++ ['u'] := by
  intro ap up
  have ea : exponent ap = ['i','k','a'] := by
    rcases ha with rfl | rfl <;> exact B173.defaultIk xs ['a']
  have eu : exponent up = ['k','a'] := by
    rcases ha with rfl | rfl <;> simp [up, exponent, residue, B173.thaSuffix,
      B159.expandInitial, B173.kEndings]
  rw [ea, eu]
  refine ⟨rfl, rfl, ?_, rfl⟩
  simp [edit, show B158.vowel 'i' = true by decide,
    B158.uEdit, (B158.ai_loss xs 'a' (by decide) .other).1]

def lexicon : List Base :=
  [.saman, .karman, .sarana, .pratijana, .sarvajana, .samyuga, .bhakta, .parisad,
   .katha, .vikatha, .guda, .kulmasa, .saktu, .apupa, .pathin, .atithi, .vasati,
   .svapati, .sabha, .tirtha, .udara]

theorem covers (b : Base) : b ∈ lexicon := by cases b <;> decide

/-- The citation names, excluding the separately interpreted case. -/
structure Reading where
  noun : Base
  sense : Sense
  plan : Plan
  deriving DecidableEq, Repr

def Reading.fromCase (x : Reading) := required x.noun x.sense

def analyses : List Reading :=
  lexicon.flatMap fun b => (readings b).flatMap fun s =>
    (select b s (required b s)).map (Reading.mk b s)

def recover (w : String) : List Reading :=
  analyses.filter fun r => spell r.plan == w

theorem analyses_iff (b : Base) (s : Sense) (p : Plan) :
    ⟨b,s,p⟩ ∈ analyses ↔ p ∈ select b s (required b s) := by
  constructor
  · intro h
    obtain ⟨x, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨t, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨q, hq, he⟩ := List.mem_map.mp h
    cases he
    exact hq
  · intro hp
    have hs := ((licensed b s (required b s)).mp (List.ne_nil_of_mem hp)).2
    exact List.mem_flatMap.mpr ⟨b, covers b, List.mem_flatMap.mpr
      ⟨s, hs, List.mem_map.mpr ⟨p, hp, rfl⟩⟩⟩

theorem recover_iff (w : String) (b : Base) (s : Sense) (p : Plan) :
    ⟨b,s,p⟩ ∈ recover w ↔ p ∈ select b s (required b s) ∧ spell p = w := by
  simp [recover, analyses_iff]

theorem roundTrip (b : Base) (s : Sense) (c : Case) (w : String) :
    w ∈ stems b s c ↔ c = required b s ∧ ∃ p, ⟨b,s,p⟩ ∈ recover w := by
  by_cases he : c = required b s
  · subst c
    simp [recover_iff, stems]
  · simp [he, stems, select]

private theorem distinct :
    ∀ a ∈ analyses, ∀ b ∈ analyses, spell a.plan = spell b.plan → a = b := by
  decide +kernel

theorem unique {a b : Reading} {w : String} (ha : a ∈ recover w) (hb : b ∈ recover w) :
    a = b := by
  simp only [recover, List.mem_filter, beq_iff_eq] at ha hb
  exact distinct a ha.1 b hb.1 (ha.2.trans hb.2.symm)

def nominative (r : Reading) (g : Paradigm.Gender) :=
  Paradigm.form ((spell r.plan).dropRight 1) g .nom .sg

def ending : Paradigm.Gender → Char
  | .masc => 'ḥ'
  | .neuter => 'm'

private theorem nomEq :
    ∀ r ∈ analyses, ∀ g ∈ [Paradigm.Gender.masc, .neuter],
      (nominative r g).data = (spell r.plan).data ++ [ending g] := by
  decide +kernel

/-- Decoding at pause can use one final letter. Recover retains the source
case, the suffix identity and the partial accent annotation. -/
def decode (w : String) : List (Reading × Paradigm.Gender) :=
  let base := String.mk w.data.dropLast
  match w.data.getLast? with
  | some 'ḥ' => (recover base).map (·, .masc)
  | some 'm' => (recover base).map (·, .neuter)
  | _ => []

private theorem restore {xs : List Char} {v : Char} (h : xs.getLast? = some v) :
    xs.dropLast ++ [v] = xs := by
  obtain ⟨_, rfl⟩ := List.getLast?_eq_some_iff.mp h
  simp

theorem decode_iff (w : String) (r : Reading) (g : Paradigm.Gender) :
    (r,g) ∈ decode w ↔ r ∈ analyses ∧ nominative r g = w := by
  have hg : g ∈ [Paradigm.Gender.masc, .neuter] := by cases g <;> decide
  constructor
  · intro h
    unfold decode at h
    dsimp only at h
    split at h <;> simp only [List.mem_map, Prod.mk.injEq, List.not_mem_nil] at h
    · rename_i hw
      obtain ⟨_, hr, rfl, rfl⟩ := h
      simp only [recover, List.mem_filter, beq_iff_eq] at hr
      refine ⟨hr.1, String.ext ?_⟩
      rw [nomEq _ hr.1 _ hg, hr.2]
      exact restore hw
    · rename_i hw
      obtain ⟨_, hr, rfl, rfl⟩ := h
      simp only [recover, List.mem_filter, beq_iff_eq] at hr
      refine ⟨hr.1, String.ext ?_⟩
      rw [nomEq _ hr.1 _ hg, hr.2]
      exact restore hw
  · rintro ⟨hr, rfl⟩
    have hw := nomEq r hr g hg
    cases g <;> simp [decode, hw, ending, recover, hr]

theorem decodeUnique {w : String} {r t : Reading} {g h : Paradigm.Gender}
    (hr : (r,g) ∈ decode w) (ht : (t,h) ∈ decode w) : r = t ∧ g = h := by
  rw [decode_iff] at hr ht
  have hg : g ∈ [Paradigm.Gender.masc, .neuter] := by cases g <;> decide
  have hh : h ∈ [Paradigm.Gender.masc, .neuter] := by cases h <;> decide
  have e := congrArg String.data (hr.2.trans ht.2.symm)
  rw [nomEq _ hr.1 _ hg, nomEq _ ht.1 _ hh] at e
  have eg := congrArg List.getLast? e
  simp only [List.getLast?_concat, Option.some.injEq] at eg
  have eq : g = h := by cases g <;> cases h <;> first | rfl | contradiction
  subst h
  exact ⟨distinct r hr.1 t ht.1 (String.ext (List.append_cancel_right e)), rfl⟩

/-! ### Check the inherited decisions, priority and reading contrasts -/

-- coverage: 4.4.98 | ordinaryFit | Locative suitability or skill gives yat. Benefit alone is excluded on the three stems, with an retention and only the triggered retroflexion.
-- connects: Panini.Batch.B092 | Panini.Batch.B197 | ordinaryFit | The retained dental of sāman and the retroflex of karman are computed in context and compared with the earlier stems.
theorem ordinaryFit (b : Base) (hb : b ∈ [.saman, .karman, .sarana]) (c : Case) :
    stems b .fit c = B092.forms b.text c (.good .skilled) ∧
    stems b .fit c = B092.forms b.text c (.good .suitable) ∧
    stems b .benefit c = [] ∧
    forms b .fit .loc .masc =
      [if b = .saman then "sāmanyaḥ" else if b = .karman then "karmaṇyaḥ" else "śaraṇyaḥ"] := by
  simp at hb
  rcases hb with rfl | rfl | rfl <;> cases c <;> decide

-- coverage: 4.4.99 | specialBenefit | The two named benefit readings keep locative khañ in place of a would-be dative cha. Saṃyuga retains ordinary fitness.
-- connects: Panini.Batch.B092 | Panini.Batch.B095 | specialBenefit | The generic benefit selector alone would miss the pratijanādi override.
theorem specialBenefit (b : Base) (hb : b = .pratijana ∨ b = .sarvajana) :
    B095.benefit .dative (.bare b.text) = [.cha] ∧
    select b .benefit .loc = simple b [.khanj] ∧ select b .benefit .dat = [] ∧
    stems b .benefit .loc = B092.forms b.text .loc (.good .beneficial) ∧
    forms b .benefit .loc .masc =
      [if b = .pratijana then "prātijanīnaḥ" else "sārvajanīnaḥ"] ∧
    forms .samyuga .fit .loc .masc = ["sāṃyugīnaḥ"] ∧
    select .samyuga .benefit .loc = [] := by
  rcases hb with rfl | rfl <;> decide

def sharedFit : List Base :=
  [.bhakta, .parisad, .katha, .vikatha, .guda, .kulmasa, .saktu,
   .pathin, .atithi, .vasati, .svapati, .sabha]

-- connects: Panini.Batch.B093 | Panini.Batch.B173 | commonStems | Independent sound operations agree in order with the twelve ordinary simple bases shared with B093.
theorem commonStems :
    ∀ b ∈ sharedFit, stems b .fit .loc =
      (B093.derive .ordinary .suitable b.text).map B093.Form.stem := by decide +kernel

-- coverage: 4.4.100 | riceAndCouncil | The graded bhakta adjective takes ṇa, also available in the divided reading for pariṣad.
-- coverage: 4.4.101 | riceAndCouncil | The same council gives two distinct nominatives, one with ṇya and one with ṇa.
theorem riceAndCouncil :
    select .bhakta .fit .loc = simple .bhakta [.na] ∧
    forms .bhakta .fit .loc .masc = ["bhāktaḥ"] ∧
    select .parisad .fit .loc = simple .parisad [.nya, .na] ∧
    forms .parisad .fit .loc .masc = ["pāriṣadyaḥ", "pāriṣadaḥ"] := by decide

-- coverage: 4.4.102 | twoTha | Both kathādi examples take ṭhak with first-vowel grade before the ika operation.
-- coverage: 4.4.103 | twoTha | Ṭhañ in the four guḍādi examples shows the short k variant only on saktu.
-- connects: Panini.Batch.B170 | Panini.Batch.B173 | twoTha | Two distinct markers condition vṛddhi while the original final decides between ika and ka.
theorem twoTha :
    [.katha, .vikatha, .guda, .kulmasa, .saktu, .apupa].map
      (fun b => (select b .fit .loc).map fun p => (p.suffix, String.mk (exponent p), spell p)) =
      [[(.thak, "ika", "kāthika")], [(.thak, "ika", "vaikathika")],
       [(.thanj, "ika", "gauḍika")], [(.thanj, "ika", "kaulmāṣika")],
       [(.thanj, "ka", "sāktuka")], [(.thanj, "ika", "āpūpika")]] := by decide

-- coverage: 5.1.2 | foodContrast | Dative saktu takes obligatory yat with u to av, unlike its locative ṭhañ derivative.
-- coverage: 5.1.4 | foodContrast | Dative apūpa permits both yat and cha while locative suitability takes ṭhañ.
-- connects: Panini.Batch.B095 | Panini.Batch.B093 | foodContrast | Use the same stem and change only the case and relation to expose a different boundary treatment.
-- connects: Panini.Derivation.Register | Panini.Batch.B173 | foodContrast | Match the dative pair in Register and contrast the locative ṭh exponents.
theorem foodContrast (b : Base) (hb : b = .saktu ∨ b = .apupa) :
    stems b .fit .dat = [] ∧ stems b .benefit .loc = [] ∧
    stems b .fit .loc = [if b = .saktu then "sāktuka" else "āpūpika"] ∧
    stems b .benefit .dat = (if b = .saktu then ["saktavya"] else ["apūpya", "apūpīya"]) ∧
    stems .apupa .benefit .dat = Register.stems .ordinary ⟨"apUpa", .benefit⟩ .dat := by
  rcases hb with rfl | rfl <;> decide

-- coverage: 4.4.104 | provisions | Four locative ḍhañ derivatives in neuter agreement. Pathin loses in in both the suitability and conformity readings.
-- coverage: 4.4.92 | provisions | Only the nonliteral pathin comparison takes the ablative yat route to pathya.
-- connects: Panini.Batch.B092 | Panini.Batch.B093 | provisions | The two pathin analyses share the loss of ṭi with different grade and affix exponents.
theorem provisions :
    [.pathin, .atithi, .vasati, .svapati].map (fun b => forms b .fit .loc .neuter) =
      [["pātheyam"], ["ātitheyam"], ["vāsateyam"], ["svāpateyam"]] ∧
    select .pathin .fit .loc = simple .pathin [.dhanj] ∧
    stems .pathin (.conforms false) .abl = ["pathya"] ∧
    stems .pathin (.conforms true) .abl = [] ∧
    stems .pathin (.conforms false) .loc = [] ∧ stems .pathin .fit .abl = [] := by decide

-- coverage: 4.4.105 | assembly | Ordinary locative sabhā has ya and final high accent.
-- coverage: 4.4.106 | assembly | Vedic sabhā has ḍha with no first-vowel grade, in contrast to the ḍhañ of 104.
-- connects: Panini.Batch.B093 | Panini.Derivation.Register | assembly | Preserve the same source register split through marker-conditioned realization and ordinary pause spelling.
theorem assembly (r : B093.Register) :
    let s := if r = .vedic then Sense.vedicFit else .fit
    stems .sabha s .loc = Register.stems r ⟨"saBA", .fit⟩ .loc ∧
    forms .sabha s .loc .masc = [if r = .vedic then "sabheyaḥ" else "sabhyaḥ"] ∧
    select .sabha .fit .loc = [⟨"saBA", .ya, .finalHigh⟩] := by
  cases r <;> decide

-- coverage: 4.4.107 | fellowStudent | Residence is with a common teacher. The same construction with the ford meaning has no path.
-- coverage: 6.3.87 | fellowStudent | The bare and prospective y readings separate, and only sa enters the single eligible derivative.
-- connects: Panini.Batch.B148 | Panini.Batch.B093 | fellowStudent | Apply the lexical teacher restriction while retaining the actual shortened first member.
theorem fellowStudent (t : B093.Tirtha) :
    B148.samanaLeft (.bare .ordinary) "tīrtha" = ["samāna"] ∧
    sameBases .tirtha = ["satIrTa"] ∧
    stems .tirtha (.resident t) .loc =
      (B093.derive .ordinary (.resident t) "samānatīrtha").map B093.Form.stem ∧
    stems .tirtha (.resident t) .loc =
      (if t = .teacher then B148.yExamples "tīrtha" else []) ∧
    forms .tirtha (.resident t) .loc .masc =
      (if t = .teacher then ["satīrthyaḥ"] else []) ∧
    select .tirtha .fit .loc = [] := by
  cases t <;> decide

-- coverage: 6.3.88 | twoBrothers | One shared-womb meaning branches at samāna, before y-initial suffix selection. Both bases undergo internal a plus u coalescence.
-- coverage: 4.4.108 | twoBrothers | The full base retains yat with high o through the selection of samānodarya.
-- coverage: 4.4.109 | twoBrothers | The shorter outcome has final high ya only, despite sharing the relation and audible exponent with the full form.
-- connects: Panini.Batch.B127 | Panini.Batch.B148 | twoBrothers | Both first-member outcomes take guṇa in the same a plus u environment.
-- connects: Panini.Batch.B148 | Panini.Batch.B093 | twoBrothers | Each prepared compound selects its own affix and accent before the resulting stems are checked against the compound module.
theorem twoBrothers :
    sameBases .udara = ["sodara", "samAnodara"] ∧
    select .udara .sharedWomb .loc =
      [⟨"sodara", .ya, .finalHigh⟩, ⟨"samAnodara", .yat, .highOnO⟩] ∧
    stems .udara .sharedWomb .loc = B148.yExamples "udara" ∧
    forms .udara .sharedWomb .loc .masc = ["sodaryaḥ", "samānodaryaḥ"] ∧
    residue .ya = residue .yat ∧
    select .udara (.resident .teacher) .loc = [] := by decide

def two (b : Base) (s : Sense) : Bool :=
  (b == .parisad && s == .fit) || (b == .apupa && s == .benefit) ||
    (b == .udara && s == .sharedWomb)

private theorem sizes :
    ∀ b ∈ lexicon, ∀ s ∈ readings b,
      (proposed b s).length = if two b s then 2 else 1 := by decide +kernel

/-- The three genuinely different causes of a second output are the
divided rule, the dative affix option and the prior compound option. -/
theorem alternatives (b : Base) (s : Sense) (c : Case) (g : Paradigm.Gender) :
    (forms b s c g).length =
      if c = required b s ∧ s ∈ readings b then if two b s then 2 else 1 else 0 := by
  simp only [forms, stems, List.length_map]
  split
  · next h =>
    rw [select, if_pos h.1]
    exact sizes b (covers b) s h.2
  · next h =>
    have he := mt (licensed b s c).mp h
    by_cases hn : select b s c = []
    · rw [hn]
      rfl
    · exact (he hn).elim

theorem hearing :
    (decode "sodaryaḥ").map (fun z => (z.1.plan.suffix, z.1.plan.accent)) =
      [(.ya, .finalHigh)] ∧
    (decode "samānodaryaḥ").map (fun z => (z.1.plan.suffix, z.1.plan.accent)) =
      [(.yat, .highOnO)] ∧
    (decode "pātheyam").map (fun z => (z.1.noun, z.1.fromCase, z.2)) =
      [(.pathin, .loc, .neuter)] ∧
    (decode "pathyam").map (fun z => (z.1.noun, z.1.fromCase, z.2)) =
      [(.pathin, .abl, .neuter)] ∧
    decode "samānatīrthyaḥ" = [] ∧ decode "sāktikaḥ" = [] := by decide +kernel

end Panini.Derivation.TrainingNames
