import Panini.Derivation.VerbalStem
import Panini.Grammar.Paradigm
import Panini.Batch.B026
import Panini.Batch.B034
import Panini.Batch.B129

/-!
# From a preverb and an event to a third singular verb

An agentive clause is supplied, including lexical identity, sense, argument
roles and beneficiary. We derive unaccented prathama ekavacana, ordinary
laṭ. For hve we also compute the luṅ replacement *before* realizing it.
These are constraints on supplied readings, not a dictionary of possible
prefix and sense combinations. There is no inference from word order or
from absence of an overt noun to absence of a semantic object.

For hveñ, ṇīñ and kṛñ the generalized fruit rule supplies the fallback.
An independent lexical grant survives explicit self-benefit. Kāśikā on
1.3.77 limits the option to the preceding five benefit rules. In contrast,
Kāśikā on 1.3.79 explicitly overrides both fruit and gandhanādi.

Sources, Kāśikāvṛtti on the indicated rules and their neighbours
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.31.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.32.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.34.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.37.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.72.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.77.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.79.htm
-/

namespace Panini.Derivation.VoicePrefixes

open Batch Grammar.Personal
open Batch.B018 (Pada)

def third : Agreement := ⟨.prathama, .eka⟩

/-- Within the ñit group, an independent grant and the fruit condition
are distinct grounds. The latter alone admits the linked-word option. -/
def resolve (direct : Bool) (fruit : B012.Fruit) : List Pada :=
  if direct then [.atmane] else (B012.byFruit fruit).map from12

-- coverage: 1.3.72 | resolve_iff | For these ñit roots, an agent-directed fruit licenses the middle independently of a lexical grant, before 1.3.79.
-- coverage: 1.3.77 | resolve_iff | Explicit self-benefit leaves an active option only in the absence of an independent grant.
theorem resolve_iff (direct : Bool) (f : B012.Fruit) :
    (.atmane ∈ resolve direct f ↔ direct = true ∨ f ≠ .other) ∧
    (.parasmai ∈ resolve direct f ↔ direct = false ∧ f ≠ .agent) := by
  cases direct <;> cases f <;> decide

/-! ## Shared śap morphology of hve and nī

Root spelling uses SLP1 for the grade operation. Śap is taken as given.
The protected e of hve before śit and the e produced from nī both undergo
ay before a. All letters emitted here have the same spelling in IAST.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.45.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
-/

inductive Thematic where
  | call | lead
  deriving DecidableEq, Repr

def stem (v : Thematic) : String :=
  let base := match v with
    | .call => "hve"
    | .lead => "nI"
  let graded := B175.regular base.toList .simple B175.sap
  let ay := (B126.beforeVowel (.p .e)).map (fun x => B175.code x.radical)
  if graded.getLast? = some 'e' then String.mk (graded.dropLast ++ ay)
  else String.mk graded

def thematic (v : Thematic) (d : Pada) :=
  stem v ++ VerbalStem.boundary (realize .lat third d)

-- coverage: 6.1.78 | thematic_grid | Before śap only the e to ay case, both underlying and from nī.
-- connects: Panini.Batch.B175 | Panini.Batch.B126 | thematic_grid | Final guṇa on nī supplies the vowel that expands before śap.
theorem thematic_grid (d : Pada) :
    thematic .call d = (if d = .atmane then "hvayate" else "hvayati") ∧
    thematic .lead d = (if d = .atmane then "nayate" else "nayati") := by
  cases d <;> exact ⟨rfl, rfl⟩

/-! ## A challenge in two tenses

The left context is read nearest-first. Augments of the verb can come
between the preverb and the root. For luṅ the result retains the pada and
cleḥ substitution, so identical aṅ choices in distinct padas stay distinct.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.53.htm
-/

def callGrant (left : List B009.Left) (challenge : Bool) : Bool :=
  (B009.plain .hve {left, rivalry := challenge} (grantSlot third)).isSome

def callAorist (left : List B009.Left) (challenge : Bool) (f : B012.Fruit) :
    List (Pada × B034.Substitute) :=
  (resolve (callGrant left challenge) f).flatMap fun d =>
    let e := if d = .atmane then B034.Ending.ta else .tip
    (B034.choices .hve .ordinary e).map (d, ·)

def callPresent (challenge : Bool) (f : B012.Fruit) : List String :=
  (resolve (callGrant [.upasarga .aa] challenge) f).map
    (fun d => "ā" ++ thematic .call d)

theorem callGrant_iff (left : List B009.Left) (c : Bool) :
    callGrant left c = true ↔
      B009.preverb left = some .ni ∨ B009.preverb left = some .sam ∨
      B009.preverb left = some .upa ∨ B009.preverb left = some .vi ∨
      (B009.preverb left = some .aa ∧ c = true) := by
  let frame : B009.Frame := {left, rivalry := c}
  rw [← B009.hve_iff frame (grantSlot third)]
  unfold callGrant
  rw [Option.isSome_iff_ne_none, ne_eq, B009.plain_none_iff]
  simp [frame]

-- coverage: 1.3.30 | aorist_sic_iff | With hve, ni, sam, upa or vi suffice for the middle sic branch regardless of the beneficiary.
-- coverage: 3.1.53 | aorist_sic_iff | On a parasmaipada branch of hve, only aṅ survives in the third singular.
-- coverage: 3.1.54 | aorist_sic_iff | Middle hve admits both aṅ and sic under precisely the computed middle conditions.
-- connects: Panini.Batch.B009 | Panini.Batch.B034 | aorist_sic_iff | Prefix recognition and rivalry license the middle luṅ alternative.
theorem aorist_sic_iff (left : List B009.Left) (c : Bool) (f : B012.Fruit) :
    ((.atmane, .sic) ∈ callAorist left c f ↔
      (B009.preverb left = some .ni ∨ B009.preverb left = some .sam ∨
       B009.preverb left = some .upa ∨ B009.preverb left = some .vi ∨
       (B009.preverb left = some .aa ∧ c = true)) ∨ f ≠ .other) ∧
    ((.atmane, .ang) ∈ callAorist left c f ↔ (.atmane, .sic) ∈ callAorist left c f) ∧
    (∀ x, (.parasmai, x) ∈ callAorist left c f →
      x = .ang ∧ callGrant left c = false ∧ f ≠ .agent) := by
  rw [← callGrant_iff left c]
  unfold callAorist
  generalize callGrant left c = g
  cases g <;> cases f <;> simp [resolve, B012.byFruit, from12,
    show B034.choices .hve .ordinary .tip = [.ang] from rfl,
    show B034.choices .hve .ordinary .ta = [.ang, .sic] from rfl]

-- coverage: 1.3.31 | challenge_iff | Āṅ with or without intervening verbal augments and no agent benefit. The present ending and availability of sic both diagnose rivalry.
-- connects: Panini.Batch.B034 | Panini.Derivation.VerbalStem | challenge_iff | Present stem and ending for āhve predict whether luṅ allows a middle sic alternative.
theorem challenge_iff (n : Nat) (c : Bool) :
    (callPresent c .other = ["āhvayate"] ↔ c = true) ∧
    (callPresent c .other = ["āhvayati"] ↔ c = false) ∧
    ((.atmane, .sic) ∈
      callAorist (List.replicate n .augment ++ [.upasarga .aa]) c .other ↔
      callPresent c .other = ["āhvayate"]) := by
  have h := (B009.preverb_iff (List.replicate n .augment ++ [.upasarga .aa]) .aa).mpr
    ⟨n, [], rfl⟩
  rw [(aorist_sic_iff _ _ _).1, h]
  cases c <;> decide

example : callAorist [.karmapravacaniya .aa] true .other = [(.parasmai, .ang)] := by
  rfl
example : callPresent false .byWord = ["āhvayati", "āhvayate"] ∧
    callPresent true .byWord = ["āhvayate"] := ⟨rfl, rfl⟩

/-! ## Kṛ, independent grants and a genuine override

The sense projections are exclusive analyses. For example, narrative
emphasis is independent of the actor's intended benefit. The argument list
can still supply a sound object regardless of the lexical sense. Prefixes
are single upasargas. Para in B010 denotes parā.
-/

inductive Prefix where
  | bare | adhi | vi | aa | upa | paraa | anu | pra
  deriving Repr, DecidableEq

def Prefix.localName : Prefix → B010.Preverbs
  | .bare => .bare | .adhi => .adhi | .vi => .vi | .aa => .aa
  | .upa => .upa | .paraa => .para | .anu => .anu | .pra => .pra

def Prefix.lateName : Prefix → B012.Preverb
  | .bare => .bare | .adhi => .adhi | .vi => .vi | .aa => .aa
  | .upa => .upa | .paraa => .paraa | .anu => .anu | .pra => .pra

def Prefix.text : Prefix → String
  | .bare => "" | .adhi => "adhi" | .vi => "vi" | .aa => "ā"
  | .upa => "upa" | .paraa => "parā" | .anu => "anu" | .pra => "pra"

inductive Doing where
  | basic (s : B010.KrSense)
  | disclose | rebuke | service | rash | improve
  | narrate (emphatic : Bool) | expend (religious : Bool)
  deriving Repr, DecidableEq

def Doing.sense : Doing → B009.Sense
  | .basic _ => .ordinary
  | .disclose => .harmfulDisclosure | .rebuke => .rebuke
  | .service => .service | .rash => .rashAct | .improve => .improveExisting
  | .narrate b => .narrate b | .expend b => .expend b

def Doing.adhiSense : Doing → B010.KrSense
  | .basic s => s
  | _ => .ordinary

abbrev Roles := List B010.Argument

def direct (p : Prefix) (s : Doing) (xs : Roles) : Bool :=
  B009.krSense s.sense ||
    decide (B010.select (.kr s.adhiSense) ⟨0, p.localName, xs⟩ = .required)

theorem direct_iff (p : Prefix) (s : Doing) (xs : Roles) :
    direct p s xs = true ↔
      B009.krSense s.sense = true ∨
      (p = .adhi ∧ (s.adhiSense = .overcome ∨ s.adhiSense = .remainUndefeated)) ∨
      (p = .vi ∧ (.object .sound ∈ xs ∨ ∀ x, B010.Argument.object x ∉ xs)) := by
  cases p <;> simp [direct, B010.select, Prefix.localName, B010.no_objects_iff]

def krPadas (p : Prefix) (s : Doing) (xs : Roles) (f : B012.Fruit) : List Pada :=
  if direct p s xs && !(decide (p = .anu ∨ p = .paraa)) then [.atmane]
  else (B012.choices (.simple .kr p.lateName) f).map from12

-- coverage: 1.3.79 | priority | Anu and parā override both direct and beneficiary-based middle grants in this fragment.
-- connects: Panini.Batch.B009 | Panini.Batch.B012 | priority | Apply the late prefix prohibition even to the seven special kṛ readings.
-- connects: Panini.Batch.B010 | Panini.Batch.B012 | priority | Other preverbs retain their independent role-conditioned grant before the regular fruit fallback.
theorem priority (p : Prefix) (s : Doing) (xs : Roles) (f : B012.Fruit) :
    krPadas p s xs f =
      if p = .anu ∨ p = .paraa then [.parasmai] else resolve (direct p s xs) f := by
  unfold krPadas
  rw [B012.krOverride]
  cases p <;> simp [Prefix.lateName, resolve, from12]

/-! ## Two grades in one kṛ derivation

The u suffix of 3.1.79 is neither tiṅ nor śit. Treat it as
ārdhadhātuka for the initial guṇa of ṛ. The later ending's p-marker
decides both whether kar weakens and whether u can undergo guṇa.
Only ti and te occur here, so there is no deletion environment for u.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.79.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.114.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.110.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.139.htm
-/

def krBody (d : Pada) : List String :=
  let e := realize .lat third d
  let a := VerbalStem.personalAffix e 't' (e.ending.toList.drop 1)
  let mark := if a.ngit then B156.Mark.ngit else .plain
  (B035.vikarana .tanadi "kṛ" none .ordinary (.sarva .kartari)).flatMap fun st =>
    if st.sign = .u then
      let src := st.left.map (fun c => if c = 'ṛ' then 'f' else c)
      let kar := B175.regular src .simple {kind := .ardha, first := 'u'}
      (B156.uForms (String.mk kar) ⟨a.first, String.mk a.rest, mark, a.sarva⟩).map
        (fun b => String.mk (B175.regular b.toList .simple a ++ a.text))
    else []

-- coverage: 3.1.79 | two_grades | Select u with kṛ and trace it to both ordinary prathama singular forms.
-- coverage: 6.4.110 | two_grades | On the weak branch kar becomes kur before u and te.
-- coverage: 7.3.84 | two_grades | Guṇa of ṛ before u and of the new final u only before strong ti.
-- connects: Panini.Batch.B035 | Panini.Batch.B156 | two_grades | Kṛ's selected u licenses the weak kar to kur rule.
-- connects: Panini.Batch.B156 | Panini.Batch.B175 | two_grades | Both the weak allomorph and final grade depend on the same ending.
theorem two_grades (d : Pada) :
    krBody d = [if d = .atmane then "kurute" else "karoti"] ∧
    ((realize .lat third d).pit = true ↔ d = .parasmai) := by
  cases d <;> exact ⟨rfl, by decide⟩

/-- Only pratiyatna among the suṭ senses is in this lexicon. The
ordinary reading excludes ornamentation, aggregation, vaikṛta and
vākyādhyāhāra. The preverb and verb are adjacent in this laṭ form. -/
def joinKr (p : Prefix) (s : Doing) (word : String) : String :=
  if p = .upa then
    let m := if s = .improve then B129.Sense.pratiyatna else .other
    String.mk (B129.sut .upa .adjacent .karoti m (word.toList.drop 1))
  else p.text ++ word

def kr (p : Prefix) (s : Doing) (xs : Roles) (f : B012.Fruit) : List String :=
  (krPadas p s xs f).flatMap (fun d => (krBody d).map (joinKr p s))

theorem late_block (p : Prefix) (s : Doing) (xs : Roles) (f : B012.Fruit)
    (h : p = .anu ∨ p = .paraa) :
    kr p s xs f = [p.text ++ "karoti"] := by
  unfold kr
  rw [priority, if_pos h]
  rcases h with rfl | rfl <;> rfl

/-- Applying the seven direct grants *after* the prefix prohibition
would put this very example in the wrong series. -/
theorem order_matters :
    direct .anu .service [] = true ∧
    kr .anu .service [] .byWord = ["anukaroti"] ∧
    kr .upa .service [] .byWord = ["upakurute"] := ⟨rfl, rfl, rfl⟩

-- coverage: 1.3.32 | upa_contrast | All seven direct readings force a middle ending with upa, even for explicit self-benefit.
-- coverage: 6.1.139 | upa_contrast | Within the selected readings only improving something existing also inserts suṭ.
-- connects: Panini.Batch.B009 | Panini.Batch.B129 | upa_contrast | Pratiyatna, the same sense for both rules, forces upaskurute while service gives upakurute.
theorem upa_contrast (s : Doing) (xs : Roles) (f : B012.Fruit) :
    kr .upa s xs f =
      if s = .improve then ["upaskurute"]
      else if B009.krSense s.sense then ["upakurute"]
      else match f with
        | .other => ["upakaroti"]
        | .agent => ["upakurute"]
        | .byWord => ["upakaroti", "upakurute"] := by
  have eq : direct .upa s xs = B009.krSense s.sense := by
    apply Bool.eq_iff_iff.mpr
    simp [direct_iff]
  unfold kr
  rw [priority, eq]
  by_cases h : s = .improve
  · subst s
    rfl
  · have out : joinKr .upa s = joinKr .upa .service := by
      funext w
      simp [joinKr, h]
    rw [out, if_neg h]
    cases B009.krSense s.sense <;> cases f <;> rfl

theorem improvement_iff (s : Doing) (xs : Roles) (f : B012.Fruit) :
    "upaskurute" ∈ kr .upa s xs f ↔ s = .improve := by
  rw [upa_contrast]
  by_cases h : s = .improve
  · simp [h]
  · rw [if_neg h, iff_false_intro h]
    cases B009.krSense s.sense <;> cases f <;> decide

-- coverage: 1.3.33 | superiority_iff | Both prasahana readings force adhikurute. The ordinary sense retains the explicit-benefit option.
-- connects: Panini.Batch.B010 | Panini.Batch.B156 | superiority_iff | An independent adhi grant excludes the strong form even for a benefit expressed by another word.
theorem superiority_iff (s : B010.KrSense) (xs : Roles) (f : B012.Fruit) :
    ("adhikurute" ∈ kr .adhi (.basic s) xs f ↔
      s = .overcome ∨ s = .remainUndefeated ∨ f ≠ .other) ∧
    ("adhikaroti" ∈ kr .adhi (.basic s) xs f ↔ s = .ordinary ∧ f ≠ .agent) := by
  have eq : direct .adhi (.basic s) xs =
      decide (s = .overcome ∨ s = .remainUndefeated) := by
    apply Bool.eq_iff_iff.mpr
    simp [direct_iff, Doing.sense, B009.krSense, Doing.adhiSense]
  unfold kr
  rw [priority, eq]
  cases s <;> cases f <;> decide

-- coverage: 1.3.34 | vi_kr_iff | A sound object licenses vikurute independently of other objects and of the fruit analysis.
-- coverage: 1.3.35 | vi_kr_iff | Intransitive vi-kṛ excludes vikaroti. Recover a nonsound transitive reading from an active form.
-- connects: Panini.Batch.B010 | Panini.Grammar.Personal | vi_kr_iff | Argument roles restrict the actual t-endings realized by the third singular paradigm.
theorem vi_kr_iff (s : Doing) (xs : Roles) (f : B012.Fruit) :
    ("vikurute" ∈ kr .vi s xs f ↔
      (B009.krSense s.sense = true ∨ B010.Argument.object .sound ∈ xs ∨
        ∀ x, B010.Argument.object x ∉ xs) ∨ f ≠ .other) ∧
    ("vikaroti" ∈ kr .vi s xs f ↔
      (B009.krSense s.sense = false ∧ B010.Argument.object .sound ∉ xs ∧
        ∃ x, B010.Argument.object x ∈ xs) ∧ f ≠ .agent) := by
  have eq : direct .vi s xs = true ↔
      B009.krSense s.sense = true ∨ B010.Argument.object .sound ∈ xs ∨
        ∀ x, B010.Argument.object x ∉ xs := by simp [direct_iff]
  have neq : direct .vi s xs = false ↔
      B009.krSense s.sense = false ∧ B010.Argument.object .sound ∉ xs ∧
        ∃ x, B010.Argument.object x ∈ xs := by
    rw [← Bool.not_eq_true, eq]
    simp
  unfold kr
  rw [priority, ← eq, ← neq]
  have row (d : Pada) : (krBody d).map (joinKr .vi s) =
      [if d = .atmane then "vikurute" else "vikaroti"] := by cases d <;> rfl
  simp only [row]
  cases direct .vi s xs <;> cases f <;> decide

/-! ## Nī and the two roles of the agent

The bearer of an emotion and the receiver of a benefit are independent.
Here the non-bodily objects that can inhere in the actor are feelings.
Only bare nī and vi-nī are spelled out.
-/

def niGrant (v : Bool) (s : B010.NiSense) (actor : Nat) (xs : Roles) : Bool :=
  decide (B010.select (.ni s) ⟨actor, if v then .vi else .bare, xs⟩ = .required)

def ni (v : Bool) (s : B010.NiSense) (actor : Nat) (xs : Roles)
    (f : B012.Fruit) : List String :=
  (resolve (niGrant v s actor xs) f).map
    (fun d => (if v then "vi" else "") ++ thematic .lead d)

theorem niGrant_iff (v : Bool) (s : B010.NiSense) (a : Nat) (xs : Roles) :
    niGrant v s a xs = true ↔
      (s ≠ .lead ∧ s ≠ .subdue) ∨ B010.Argument.object (.feeling a) ∈ xs := by
  cases s <;> simp [niGrant, B010.select]

-- coverage: 1.3.36 | ni_forms | The seven listed readings of nī, distinguished from lead and subdue, require the middle independently of argument and fruit grants.
-- coverage: 1.3.37 | ni_forms | The actor's internal non-bodily object licenses the middle even without the seven readings.
-- connects: Panini.Batch.B010 | Panini.Batch.B012 | ni_forms | An object-based grant takes precedence over the explicit-benefit option.
-- connects: Panini.Batch.B010 | Panini.Batch.B126 | ni_forms | The bearer-sensitive decision selects the endings attached after final e expands in nī.
theorem ni_forms (v : Bool) (s : B010.NiSense) (a : Nat) (xs : Roles) (f : B012.Fruit) :
    ((if v then "vinayate" else "nayate") ∈ ni v s a xs f ↔
      ((s ≠ .lead ∧ s ≠ .subdue) ∨ B010.Argument.object (.feeling a) ∈ xs) ∨ f ≠ .other) ∧
    ((if v then "vinayati" else "nayati") ∈ ni v s a xs f ↔
      ((s = .lead ∨ s = .subdue) ∧ B010.Argument.object (.feeling a) ∉ xs) ∧ f ≠ .agent) := by
  have neg : niGrant v s a xs = false ↔
      (s = .lead ∨ s = .subdue) ∧ B010.Argument.object (.feeling a) ∉ xs := by
    rw [← Bool.not_eq_true, niGrant_iff]
    cases s <;> simp
  unfold ni
  rw [← niGrant_iff v s a xs, ← neg]
  generalize niGrant v s a xs = g
  cases v <;> cases g <;> cases f <;> decide

/-- A minimal comparison with a single object, excluding other grounds.
One and the same reading cannot license both middle forms. -/
theorem vi_comparison (a : Nat) (x : B010.Theme) :
    ("vikurute" ∈ kr .vi (.basic .ordinary) [.object x] .other ↔ x = .sound) ∧
    ("vinayate" ∈ ni true .subdue a [.object x] .other ↔ x = .feeling a) ∧
    ¬ ("vikurute" ∈ kr .vi (.basic .ordinary) [.object x] .other ∧
       "vinayate" ∈ ni true .subdue a [.object x] .other) := by
  have hh : (if true then "vinayate" else "nayate") = "vinayate" := rfl
  have hn := (ni_forms true .subdue a [.object x] .other).1
  rw [hh] at hn
  have h0 : ¬ ∀ z, B010.Argument.object z ∉ [.object x] :=
    fun h => h x (by simp)
  simp [(vi_kr_iff _ _ _).1, hn, Doing.sense, B009.krSense, h0, eq_comm]
  rintro rfl
  simp

example : kr .vi (.basic .ordinary) [.instrument .sound, .object .other] .other =
    ["vikaroti"] ∧
    kr .vi (.basic .ordinary) [.instrument .sound] .other = ["vikurute"] := ⟨rfl, rfl⟩

example : ni true .subdue 5 [.instrument (.feeling 5), .object (.bodyPart 5),
    .object (.feeling 8)] .byWord = ["vinayati", "vinayate"] ∧
    ni true .subdue 5 [.object (.feeling 5)] .byWord = ["vinayate"] := ⟨rfl, rfl⟩

/-! ## Kram, a lexical restriction and two independent sources of choice

We follow the qualification *jyotirudgamane* in the commentary on 1.3.40.
Only rise of a luminous body receives B010's technical rise tag. Other
rising, such as smoke, falls into the residual motion class. Stride means
movement of the feet. Beginning is the shared sense of pra and upa. This
derivation computes the grade by the general śit rule of 7.3.76 throughout.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.38.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.39.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.40.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.41.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.42.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.43.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.70.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.3.76.htm
-/

inductive Motion where
  | unimpeded | zeal | expansion | rise (luminary : Bool) | stride | begin | go
  deriving DecidableEq, Repr

def Motion.sense : Motion → B010.KramSense
  | .unimpeded => .unimpeded
  | .zeal => .zeal
  | .expansion => .expansion
  | .rise true => .rise
  | .stride => .stride
  | .begin => .begin
  | .rise false | .go => .go

def movement (p : Prefix) (m : Motion) :=
  B010.select (.kram m.sense) ⟨0, p.localName, []⟩

/-- Independent description of the mandatory contexts by meaning. -/
def required (p : Prefix) : Motion → Bool
  | .unimpeded | .zeal | .expansion => decide (p ∈ [Prefix.bare, .upa, .paraa])
  | .rise light => light && decide (p = .aa)
  | .stride => decide (p = .vi)
  | .begin => decide (p = .pra ∨ p = .upa)
  | .go => false

theorem movement_iff (p : Prefix) (m : Motion) :
    movement p m =
      if required p m then .required else if p = .bare then .optional else .residual := by
  cases m with
  | rise b => cases b <;> cases p <;> rfl
  | _ => cases p <;> rfl

def stepForms (p : Prefix) (m : Motion) (d : Pada) : List String :=
  let stages := VerbalStem.branches (.kram p.localName m.sense) .agent d
  stages.map fun t =>
    p.text ++ (VerbalStem.front t ++ VerbalStem.boundary (realize .lat third d))

def kram (p : Prefix) (m : Motion) : List String :=
  (movement p m).padas.flatMap (fun d => stepForms p m (from10 d))

def shortPair (p : Prefix) := [p.text ++ "kramyate", p.text ++ "kramate"]
def longPair (p : Prefix) := [p.text ++ "krāmyati", p.text ++ "krāmati"]

-- coverage: 3.1.70 | kram_exact | Retain both śyan and śap on each selected kram branch.
-- coverage: 7.3.76 | kram_exact | Both stems lengthen on precisely the parasmaipada branches in this third singular present.
-- coverage: 1.3.38 | kram_exact | Unimpeded movement, zeal and expansion mandate the short pair on bare kram.
-- coverage: 1.3.39 | kram_exact | Only upa and parā retain that mandate among these prefixes.
-- coverage: 1.3.43 | kram_exact | Bare kram outside the three senses admits all four outputs, preserving both independent choices.
-- connects: Panini.Batch.B010 | Panini.Derivation.VerbalStem | kram_exact | The voice decision controls which stem and ending pairs survive, including the four-way option.
-- connects: Panini.Batch.B010 | Panini.Batch.B174 | kram_exact | The lexical choice determines ā on both parasmaipada stems.
theorem kram_exact (p : Prefix) (m : Motion) :
    kram p m =
      (if required p m ∨ p = .bare then shortPair p else []) ++
      (if required p m then [] else longPair p) := by
  have forms (d : Pada) : stepForms p m d =
      if d = .atmane then shortPair p else longPair p := by
    cases d <;> rfl
  unfold kram
  rw [movement_iff]
  simp only [forms]
  by_cases hp : p = .bare <;> cases required p m <;>
    simp [hp, B010.Choice.padas, from10, shortPair, longPair]

/-- Exactly which spelling evidence diagnoses a mandatory or optional
grant? A parasmaipada form excludes the mandate. A middle spelling alone
is inconclusive for the unprefixed verb. -/
theorem kram_inverse (p : Prefix) (m : Motion) :
    (p.text ++ "kramate" ∈ kram p m ↔ required p m = true ∨ p = .bare) ∧
    (p.text ++ "krāmyati" ∈ kram p m ↔ required p m = false) ∧
    (p.text ++ "kramyate" ∈ kram p m ↔ p.text ++ "kramate" ∈ kram p m) ∧
    (p.text ++ "krāmati" ∈ kram p m ↔ p.text ++ "krāmyati" ∈ kram p m) := by
  rw [kram_exact]
  cases required p m <;> cases p <;> decide

-- coverage: 1.3.40 | recover_motion | In this motion inventory ākramate diagnoses a rising luminous body, excluding smoke per the Kāśikā's qualification.
-- coverage: 1.3.41 | recover_motion | Vikramate identifies foot movement, including rejection of the bare triad after vi.
-- coverage: 1.3.42 | recover_motion | The paired short spellings after pra and upa identify beginning uniquely.
theorem recover_motion (m : Motion) :
    ("ākramate" ∈ kram .aa m ↔ m = .rise true) ∧
    ("vikramate" ∈ kram .vi m ↔ m = .stride) ∧
    (("prakramate" ∈ kram .pra m ∧ "upakramate" ∈ kram .upa m) ↔ m = .begin) ∧
    (("upakramate" ∈ kram .upa m ∧ "parākramate" ∈ kram .paraa m) ↔
      m = .unimpeded ∨ m = .zeal ∨ m = .expansion) := by
  have h (p : Prefix) := (kram_inverse p m).1
  rw [show "ākramate" = Prefix.aa.text ++ "kramate" from rfl,
      show "vikramate" = Prefix.vi.text ++ "kramate" from rfl,
      show "prakramate" = Prefix.pra.text ++ "kramate" from rfl,
      show "upakramate" = Prefix.upa.text ++ "kramate" from rfl,
      show "parākramate" = Prefix.paraa.text ++ "kramate" from rfl,
      h, h, h, h, h]
  cases m with
  | rise b => cases b <;> decide
  | _ => decide

example : kram .bare .go = ["kramyate", "kramate", "krāmyati", "krāmati"] ∧
    kram .bare .zeal = ["kramyate", "kramate"] ∧
    kram .vi .zeal = ["vikrāmyati", "vikrāmati"] := ⟨rfl, rfl, rfl⟩
/-! ## A case contrast predicted by the same improvement reading

Kāśikā on 1.3.32 explicitly links ṣaṣṭhī and suṭ. Compare the contrasting
construals with edhodaka in
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.53.htm

We use one unexpressed object with upa-kṛ. Direct construal gives the
accusative. For a relational construal this query asks only for the
specific genitive of 2.3.53, excluding independent residual relations
under 2.3.50. The nominal input supplies a singular neuter stem minus
its final a. Edhodaka is taken as an opaque stem with regular endings.
No analysis of how edhas and udaka combine is attempted. Accusative
and genitive here have the same spelling before sandhi as at pause.
-/

def upaCases (s : Doing) (c : B026.Construal) : List B026.Vibhakti :=
  let reading := if s = .improve then B026.Sense.addQuality true else .other
  B026.governed ⟨.kr, reading, [.upa], .entity⟩ .object c

def upaClause (base : String) (s : Doing) (c : B026.Construal) (f : B012.Fruit) :
    List (String × String) :=
  let casesHere := upaCases s c
  let nouns := casesHere.flatMap fun row =>
    match row with
    | .acc => Grammar.Paradigm.forms base .neuter .acc .sg
    | .gen => Grammar.Paradigm.forms base .neuter .gen .sg
    | _ => []
  nouns.flatMap fun noun =>
    (kr .upa s [.object .other] f).map (noun, ·)

-- coverage: 2.3.53 | specific_genitive_iff | The specific genitive and verbal suṭ coincide in this limited upa-kṛ lexicon, with the accusative preserved on direct construal.
-- connects: Panini.Batch.B026 | Panini.Batch.B129 | specific_genitive_iff | The sense that licenses a relational object genitive can be recovered from the inflected verb alone.
theorem specific_genitive_iff (s : Doing) (f : B012.Fruit) :
    (upaCases s .relational = [.gen] ↔
      "upaskurute" ∈ kr .upa s [.object .other] f) ∧
    upaCases s .direct = [.acc] := by
  rw [improvement_iff]
  by_cases h : s = .improve
  · subst s
    exact ⟨by decide, rfl⟩
  · simp only [upaCases, if_neg h, iff_false_intro h]
    exact ⟨by decide, rfl⟩

-- connects: Panini.Batch.B026 | Panini.Grammar.Paradigm | clause_exact | Trace a direct or relational construal through ordinary short-a inflection to every compatible verb choice.
theorem clause_exact (base : String) (s : Doing) (f : B012.Fruit) :
    upaClause base s .relational f =
      (if s = .improve then [(base ++ "asya", "upaskurute")] else []) ∧
    upaClause base s .direct f =
      (kr .upa s [.object .other] f).map (base ++ "am", ·) := by
  have hg : Grammar.Paradigm.forms base .neuter .gen .sg = [base ++ "asya"] := by
    unfold Grammar.Paradigm.forms
    generalize (_ == 'R') = b
    cases b <;> rfl
  have ha : Grammar.Paradigm.forms base .neuter .acc .sg = [base ++ "am"] := by
    unfold Grammar.Paradigm.forms
    generalize (_ == 'R') = b
    cases b <;> rfl
  have casesRel : upaCases s .relational =
      (if s = .improve then [.gen] else []) := by
    by_cases h : s = .improve <;> simp only [upaCases, h, ↓reduceIte] <;> rfl
  constructor
  · unfold upaClause
    rw [casesRel]
    by_cases h : s = .improve
    · subst s
      simp [hg, upa_contrast]
    · simp [h]
  · unfold upaClause
    rw [(specific_genitive_iff s f).2]
    simp [ha]

def edhodaka (c : B026.Construal) (f : B012.Fruit) : List String :=
  (upaClause "edhodak" .improve c f).flatMap fun (noun, verb) =>
    if noun.toList.getLast? = some 'a' ∧ verb.toList.head? = some 'u' then
      B127.realize (String.mk noun.toList.dropLast) (.pada .short) (.plain .u)
        (String.mk verb.toList.tail)
    else [noun ++ verb]

-- coverage: 6.1.87 | edhodaka_contrast | Only the relational genitive supplies a plus u in edhodakasyopaskurute.
-- connects: Panini.Grammar.Paradigm | Panini.Batch.B127 | edhodaka_contrast | The construal-dependent case ending determines whether the actual object and verb coalesce.
theorem edhodaka_contrast (f : B012.Fruit) :
    edhodaka .relational f = ["edhodakasyopaskurute"] ∧
    edhodaka .direct f = ["edhodakamupaskurute"] := by
  unfold edhodaka
  rw [(clause_exact _ _ _).1, (clause_exact _ _ _).2, upa_contrast]
  exact ⟨rfl, rfl⟩

end Panini.Derivation.VoicePrefixes
