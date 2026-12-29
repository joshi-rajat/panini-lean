import Std

/-!
# Gender and substitutions in Aṣṭādhyāyī 2.4.27–46

The rule numbers are those of entries 561–580 in the pinned project text.
Conditions, examples and exclusions follow Jayāditya and Vāmana, Kāśikāvṛtti
on 2.4.26–46.
https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/चतुर्थः_पादः
https://ashtadhyayi.com/kashika/9

These operations run on already analysed inputs. They compute agreement
features or select a replacement before later sound changes. Eligibility for
compounding or suffixation, semantic disambiguation, final inflection and
sandhi are outside this fragment. In particular, absence of an operation here
leaves other rules free to apply.
-/

namespace Panini.Batch.B029

inductive Register where
  | ordinary | vedic
  deriving DecidableEq, Repr

inductive Gender where
  | masc | fem | neut
  deriving DecidableEq, Repr

/-! ## 2.4.27–31

Distinguish the coordinated members of an itaretara-dvandva from the
collective reading of 2.4.17. A right member rātra, ahna or aha is already
the result of samāsānta formation. A noun merely ending in the same sounds
must be supplied as 'plain'. We select the compound's gender before any
independent lexical alternatives. For śiśira we take the neuter reading
used in the Kāśikā's ordinary-register contrast.
-/

inductive Left where
  | ashva | hemanta | ahan | negation | other
  deriving DecidableEq, Repr

inductive Right where
  | vadava | shishira | patha | ratra | ahna | aha | plain (g : Gender)
  deriving DecidableEq, Repr

inductive CoordNumber where
  | dual | plural
  deriving DecidableEq, Repr

inductive Construction where
  | coordinate (n : CoordNumber)
  | collective
  | tatpurusha
  | bahuvrihi (referentGender : Gender)
  deriving DecidableEq, Repr

/-- Where the first member governs, return its gender.
The two Vedic exceptions take priority over the ordinary final member. -/
def firstAgreement : Register → Left → Right → Option Gender
  | _, .ashva, .vadava => some .masc
  | .vedic, .hemanta, .shishira => some .masc
  | .vedic, .ahan, .ratra => some .neut
  | _, _, _ => none

def finalAgreement : Right → Gender
  | .plain g => g
  | .vadava => .fem
  | .shishira => .neut
  | .patha | .ratra | .ahna | .aha => .masc

def compoundGender (r : Register) (c : Construction) (a : Left) (b : Right) : Gender :=
  match c with
  | .coordinate _ => (firstAgreement r a b).getD (finalAgreement b)
  | .collective => .neut
  | .tatpurusha => if a = .negation ∧ b = .patha then .neut else finalAgreement b
  | .bahuvrihi g => g

-- coverage: 2.4.27 | horseMareAgreement | Masculine agreement in both noncollective numbers, contrasted with the neuter collective.
theorem horseMareAgreement (r : Register) (n : CoordNumber) :
    compoundGender r (.coordinate n) .ashva .vadava = .masc ∧
    compoundGender r (.collective) .ashva .vadava = .neut ∧
    compoundGender r (.coordinate n) .other .vadava = .fem := by
  cases r <;> cases n <;> decide

-- coverage: 2.4.28 | seasonalAgreement | Vedic and ordinary agreement differ for hemanta with śiśira and ahan with rātra, across dual and plural.
theorem seasonalAgreement (r : Register) (n : CoordNumber) :
    (compoundGender r (.coordinate n) .hemanta .shishira = .masc ↔ r = .vedic) ∧
    (compoundGender r (.coordinate n) .ahan .ratra = .neut ↔ r = .vedic) ∧
    (r = .ordinary →
      compoundGender r (.coordinate n) .hemanta .shishira = .neut ∧
      compoundGender r (.coordinate n) .ahan .ratra = .masc) := by
  cases r <;> cases n <;> decide

-- coverage: 2.4.29 | dayNightAgreement | The three derived final members give masculine agreement in tatpuruṣas and ordinary noncollective dvandvas.
theorem dayNightAgreement (r : Register) (n : CoordNumber) (a : Left) (b : Right)
    (h : b = .ratra ∨ b = .ahna ∨ b = .aha) :
    compoundGender r .tatpurusha a b = .masc ∧
    compoundGender .ordinary (.coordinate n) a b = .masc := by
  rcases h with rfl | rfl | rfl <;> cases a <;> exact ⟨rfl, rfl⟩

-- coverage: 2.4.30 | apathaAgreement | Negative tatpuruṣa apatha is neuter, while a bahuvrīhi agrees with its external referent.
theorem apathaAgreement (r : Register) (g : Gender) :
    compoundGender r .tatpurusha .negation .patha = .neut ∧
    compoundGender r (.bahuvrihi g) .negation .patha = g ∧
    compoundGender r .tatpurusha .other .patha = .masc := by
  exact ⟨rfl, rfl, rfl⟩

inductive Homonym where
  | padma | shankha
  deriving DecidableEq, Repr

inductive Reading where
  | aquatic | treasure
  deriving DecidableEq, Repr

/-- Four witnesses from the ardharcādi list. The two homonyms include
the sense restriction stated by the Kāśikā on 2.4.31. -/
inductive Lexeme where
  | ardharca | gomaya
  | ambiguous (word : Homonym) (sense : Reading)
  deriving DecidableEq, Repr

def genders : Lexeme → List Gender
  | .ambiguous _ .treasure => [.masc]
  | _ => [.masc, .neut]

-- coverage: 2.4.31 | ardharcaAlternatives | Masculine and neuter for ardharca, gomaya and aquatic padma or śaṅkha, with neuter excluded for treasures.
theorem ardharcaAlternatives (w : Homonym) (s : Reading) (g : Gender) :
    (g ∈ genders .ardharca ↔ g = .masc ∨ g = .neut) ∧
    (g ∈ genders .gomaya ↔ g = .masc ∨ g = .neut) ∧
    (g ∈ genders (.ambiguous w s) ↔ g = .masc ∨ g = .neut ∧ s = .aquatic) := by
  cases w <;> cases s <;> cases g <;> decide

/-! ## 2.4.32–34

A restricted discourse consists of a previous predication, if any, and a
current one. Referent IDs may name groups. Distinct predication IDs mean
separate assertions or instructions. This captures the Kāśikā's exclusion
of simply pointing at a staff within a single instruction (2.4.34).

Use masculine inflection, hence the special neuter singular enad mentioned
in the vārttika does not arise. See 4.1.2 for ṭā and the two os slots.
https://sanskritdictionary.com/panini/4-1-2
https://sanskritvidya.com/panini/2/4/34
-/

structure Mention where
  refId : Nat
  predId : Nat
  deriving Repr

inductive Pronoun where
  | idam | etad
  deriving DecidableEq, Repr

inductive Case where
  | nom | acc | ins | dat | abl | gen | loc
  deriving DecidableEq, Repr

def Case.index : Case → Nat
  | .nom => 1
  | .acc => 2
  | .ins => 3
  | .dat => 4
  | .abl => 5
  | .gen => 6
  | .loc => 7

inductive Number where
  | sg | du | pl
  deriving DecidableEq, Repr

inductive Ending where
  | sup (c : Case) (n : Number)
  | tra | tas
  deriving DecidableEq, Repr

inductive Accent where
  | unchanged | anudatta
  deriving DecidableEq, Repr

structure Change where
  base : String
  stemAccent : Accent
  suffixAccent : Accent
  deriving DecidableEq, Repr

/-- Aś is represented after loss of the indicatory ś. The specific
ena replacement takes priority over the third-and-later case rule. -/
def repeatPlan (p : Pronoun) : Ending → Option Change
  | .sup .acc _ | .sup .ins .sg | .sup .gen .du | .sup .loc .du =>
    some ⟨"ena", .anudatta, .unchanged⟩
  | .sup c _ =>
    if p = .idam ∧ 3 ≤ c.index then some ⟨"a", .anudatta, .unchanged⟩ else none
  | .tra | .tas =>
    if p = .etad then some ⟨"a", .anudatta, .anudatta⟩ else none

def anaphora (previous : Option Mention) (now : Mention) (p : Pronoun) (e : Ending) :
    Option Change :=
  match previous with
  | none => none
  | some a =>
    if a.refId = now.refId ∧ a.predId ≠ now.predId then repeatPlan p e else none

theorem repeatConditions (a b : Mention) (p : Pronoun) (e : Ending) (x : Change) :
    anaphora (some a) b p e = some x ↔
      (a.refId = b.refId ∧ a.predId ≠ b.predId) ∧ repeatPlan p e = some x := by
  by_cases h : a.refId = b.refId ∧ a.predId ≠ b.predId <;> simp [anaphora, h]

-- coverage: 2.4.32 | idamOblique | Exact masculine slots for low-pitched a from repeated idam after accounting for the ena exceptions.
theorem idamOblique (a b : Mention) (c : Case) (n : Number) :
    anaphora (some a) b .idam (.sup c n) = some ⟨"a", .anudatta, .unchanged⟩ ↔
      (a.refId = b.refId ∧ a.predId ≠ b.predId) ∧
      3 ≤ c.index ∧ ¬ (c = .ins ∧ n = .sg ∨ (c = .gen ∨ c = .loc) ∧ n = .du) := by
  rw [repeatConditions]
  exact and_congr Iff.rfl (by cases c <;> cases n <;> decide)

-- coverage: 2.4.33 | bothAccentsLow | Only repeated etad before tra or tas instructs low pitch on both base and suffix in this fragment.
theorem bothAccentsLow (a b : Mention) (p : Pronoun) (e : Ending) :
    anaphora (some a) b p e = some ⟨"a", .anudatta, .anudatta⟩ ↔
      (a.refId = b.refId ∧ a.predId ≠ b.predId) ∧
      p = .etad ∧ (e = .tra ∨ e = .tas) := by
  rw [repeatConditions]
  apply and_congr Iff.rfl
  cases e with
  | sup c n => cases p <;> cases c <;> cases n <;> decide
  | tra | tas => cases p <;> decide

-- coverage: 2.4.34 | enaSlots | Both masculine demonstratives take low-pitched ena precisely in accusative, instrumental singular and genitive or locative dual on renewed reference.
theorem enaSlots (a b : Mention) (p : Pronoun) (c : Case) (n : Number) :
    anaphora (some a) b p (.sup c n) = some ⟨"ena", .anudatta, .unchanged⟩ ↔
      (a.refId = b.refId ∧ a.predId ≠ b.predId) ∧
      (c = .acc ∨ c = .ins ∧ n = .sg ∨ (c = .gen ∨ c = .loc) ∧ n = .du) := by
  rw [repeatConditions]
  exact and_congr Iff.rfl (by cases p <;> cases c <;> cases n <;> decide)

theorem noRenewal (a : Mention) (p : Pronoun) (e : Ending) :
    anaphora none a p e = none ∧ anaphora (some a) a p e = none ∧
    anaphora (some a) ⟨a.refId + 1, a.predId + 1⟩ p e = none := by
  simp [anaphora]

/-! ## 2.4.35–46

Use intended suffix contexts as in the Kāśikā on 2.4.35 (viṣayasaptamī).
The ārdhadhātuka distinction is local to these contexts. In particular,
liṅ in a blessing differs from injunctive liṅ, and luṅ names the intended
aorist construction with its intervening affix still to be supplied.
See also 3.4.113–116 at https://learnsanskrit.org/vyakarana/tinanta/tin-siddhi/
and 2.4.36 at https://ashtadhyayi.com/sutraani/2/4/36 .

Outputs are ordered lists of possible bases, with the original first if
retained. Phonemic spelling suppresses the ḷ marker of ghas and articulatory
i of jagdh, vay and gam. The final a of vadha remains at this stage.
No later reduplication, grading, augment or loss of final a is computed.
Inputs assume independently licensed root, sense, pada and suffix choices.
Lexical exceptions such as anna, additions in vārttikas, and the extensions
after 2.4.46 (in particular iṇ before san) are outside the operation.
-/

inductive Sense where
  | motion | informing
  deriving DecidableEq, Repr

inductive Root where
  | ad | ven | han | inRoot (sense : Sense)
  deriving DecidableEq, Repr

def Root.original : Root → String
  | .ad => "ad"
  | .ven => "ve"
  | .han => "han"
  | .inRoot _ => "i"

inductive Pada where
  | parasmai | atmane
  deriving DecidableEq, Repr

inductive LinUse where
  | blessing | injunction
  deriving DecidableEq, Repr

/-- 'deriv' is for other derivational suffixes, distinct from the named
triggers. One IAST segment per element, with separate it markers in order.
For example, kta contributes ["t", "a"] with markers ["k"]. -/
inductive Trigger where
  | deriv (visible markers : List String)
  | lyap | san | ghan | ap | nic
  | lat | lit | lun (p : Pada) | lin (u : LinUse) (p : Pada)
  deriving DecidableEq, Repr

def Trigger.ardha : Trigger → Bool
  | .lat | .lin .injunction _ => false
  | .deriv _ m => decide ("ś" ∉ m)
  | _ => true

structure Context where
  register : Register
  priorMember : Option String
  deriving Repr

def prose : Context := ⟨.ordinary, none⟩

def ktin : Trigger := .deriv ["t", "i"] ["k", "n"]

/-- The sole extension modelled for Vedic bahulam is the derivation behind
sagdhi in Vājasaneyi Saṃhitā 18.9, analysed as samāna plus a derivative
with ktin in the Nyāsa on 2.4.39.
https://sanskritvidya.com/panini/2/4/39

This one attested context overrides the ordinary t-initial kit result.
Other Vedic evidence, including the alternative analyses of ghastām,
is left open. No general free choice of ghas in Vedic is inferred. -/
def derivedAd (c : Context) (v m : List String) : String :=
  if c.register = .vedic ∧ c.priorMember = some "samāna" ∧ Trigger.deriv v m = ktin
  then "ghas"
  else if v.head? = some "t" ∧ "k" ∈ m then "jagdh" else "ad"

def bases (c : Context) (r : Root) (t : Trigger) : List String :=
  if t.ardha then
    match r, t with
    | .ad, .lyap => ["jagdh"]
    | .ad, .deriv visible markers => [derivedAd c visible markers]
    | .ad, .lun _ | .ad, .san | .ad, .ghan | .ad, .ap => ["ghas"]
    | .ad, .lit => [r.original, "ghas"]
    | .ven, .lit => [r.original, "vay"]
    | .han, .lin _ _ | .han, .lun .parasmai => ["vadha"]
    | .han, .lun .atmane => [r.original, "vadha"]
    | .inRoot _, .lun _ => ["gā"]
    | .inRoot .motion, .nic => ["gam"]
    | _, _ => [r.original]
  else [r.original]

-- coverage: 2.4.35 | scopeAndLing | In the 2.4.36–46 fragment every substitution requires the intended ārdhadhātuka environment, with han illustrating the distinction.
theorem scopeAndLing (c : Context) (r : Root) (t : Trigger) (p : Pada) :
    (bases c r t ≠ [r.original] → t.ardha = true) ∧
    bases c .han (.lin .injunction p) = ["han"] ∧
    bases c .han (.lin .blessing p) = ["vadha"] := by
  refine ⟨?_, rfl, rfl⟩
  intro h
  by_cases ha : t.ardha = true
  · exact ha
  · exact (h (by simp [bases, ha])).elim

-- coverage: 2.4.36 | jagdhConditions | In ordinary prose ad takes jagdh with lyap, or for other derivational endings exactly with initial t and marker k within scope.
theorem jagdhConditions (v m : List String) :
    bases prose .ad .lyap = ["jagdh"] ∧
    (bases prose .ad (.deriv v m) = ["jagdh"] ↔
      "ś" ∉ m ∧ v.head? = some "t" ∧ "k" ∈ m) := by
  refine ⟨rfl, ?_⟩
  by_cases h : "ś" ∈ m <;> by_cases hk : v.head? = some "t" ∧ "k" ∈ m <;>
    simp [bases, Trigger.ardha, derivedAd, prose, Root.original, h, hk]

/-- kta, the non-t initial yaK and the non-kit tavya distinguish the
two necessary conditions independently. -/
theorem jagdhBoundary :
    bases prose .ad (.deriv ["t", "a"] ["k"]) = ["jagdh"] ∧
    bases prose .ad (.deriv ["y", "a"] ["k"]) = ["ad"] ∧
    bases prose .ad (.deriv ["t", "a", "v", "y", "a"] []) = ["ad"] := by
  decide

-- coverage: 2.4.37 | obligatoryGhas | Exact ordinary triggers of compulsory ghas for ad include both aorist padas and san alongside the two nominal suffixes.
theorem obligatoryGhas (t : Trigger) :
    bases prose .ad t = ["ghas"] ↔
      t = .lun .parasmai ∨ t = .lun .atmane ∨ t = .san ∨ t = .ghan ∨ t = .ap := by
  cases t with
  | deriv v m =>
    by_cases h : "ś" ∈ m <;> by_cases hk : v.head? = some "t" ∧ "k" ∈ m <;>
      simp [bases, Trigger.ardha, derivedAd, prose, Root.original, h, hk]
  | lin u p => cases u <;> cases p <;> decide
  | lun p => cases p <;> decide
  | _ => decide

-- coverage: 2.4.38 | nominalGhas | Among the four roots only ad undergoes replacement with ghas at both ghañ and ap, assuming suffix licensing.
theorem nominalGhas (c : Context) (r : Root) :
    (bases c r .ghan = ["ghas"] ↔ r = .ad) ∧
    (bases c r .ap = ["ghas"] ↔ r = .ad) := by
  cases r <;> simp [bases, Trigger.ardha, Root.original]

-- coverage: 2.4.39 | sagdhiExtension | The attested Vedic samāna plus ad with ktin takes ghas over the ordinary kit treatment in this single-witness model.
theorem sagdhiExtension (c : Context) :
    bases c .ad ktin =
      if c.register = .vedic ∧ c.priorMember = some "samāna" then ["ghas"] else ["jagdh"] := by
  by_cases h : c.register = .vedic ∧ c.priorMember = some "samāna" <;>
    simp [bases, ktin, Trigger.ardha, derivedAd, h]

-- coverage: 2.4.40 | adPerfect | Exactly the two bases ad and ghas are admitted before liṭ, contrasting with compulsory ghas before san.
theorem adPerfect (c : Context) (x : String) :
    (x ∈ bases c .ad .lit ↔ x = "ad" ∨ x = "ghas") ∧
    (x ∈ bases c .ad .san ↔ x = "ghas") := by
  simp [bases, Trigger.ardha, Root.original]

-- coverage: 2.4.41 | vePerfect | Veñ shares the perfect option but selects vay, with no extension to present-tense laṭ.
theorem vePerfect (c : Context) (x : String) :
    (x ∈ bases c .ven .lit ↔ x = "ve" ∨ x = "vay") ∧
    (x ∈ bases c .ven .lat ↔ x = "ve") := by
  simp [bases, Trigger.ardha, Root.original]

-- coverage: 2.4.42 | hanBlessing | Han takes vadha exactly in the blessing use of liṅ regardless of pada in this fragment.
theorem hanBlessing (c : Context) (p : Pada) (u : LinUse) :
    (bases c .han (.lin u p) = ["vadha"] ↔ u = .blessing) ∧
    (bases c .han (.lin u p) = ["han"] ↔ u = .injunction) := by
  cases u <;> simp [bases, Trigger.ardha, Root.original]

-- coverage: 2.4.43 | hanAorist | Vadha is always available to han in luṅ and obligatory in the parasmaipada.
theorem hanAorist (c : Context) (p : Pada) :
    "vadha" ∈ bases c .han (.lun p) ∧
    (bases c .han (.lun p) = ["vadha"] ↔ p = .parasmai) := by
  cases p <;> simp [bases, Trigger.ardha, Root.original]

-- coverage: 2.4.44 | optionalBases | Among the represented forms of han only ātmanepada luṅ permits both stems, distinct from the two liṭ options.
theorem optionalBases (c : Context) (r : Root) (t : Trigger) :
    (bases c r t).length = 2 ↔
      (r = .ad ∨ r = .ven) ∧ t = .lit ∨ r = .han ∧ t = .lun .atmane := by
  cases t with
  | deriv v m =>
    by_cases h : "ś" ∈ m <;> cases r <;> simp [bases, Trigger.ardha, h]
  | lun p => cases p <;> cases r <;> simp [bases, Trigger.ardha]
  | lin u p => cases u <;> cases r <;> simp [bases, Trigger.ardha]
  | nic =>
    cases r with
    | inRoot s => cases s <;> simp [bases, Trigger.ardha]
    | _ => simp [bases, Trigger.ardha]
  | _ => cases r <;> simp [bases, Trigger.ardha]

theorem middleHan (c : Context) (x : String) :
    x ∈ bases c .han (.lun .atmane) ↔ x = "han" ∨ x = "vadha" := by
  simp [bases, Trigger.ardha, Root.original]

-- coverage: 2.4.45 | iAorist | The luṅ substitute gā of iṇ is obligatory across padas, unlike the middle aorist of han.
theorem iAorist (c : Context) (p : Pada) (s : Sense) :
    bases c (.inRoot s) (.lun p) = ["gā"] ∧
    ((bases c .han (.lun p)).length = (bases c (.inRoot s) (.lun p)).length ↔
      p = .parasmai) := by
  cases p <;> simp [bases, Trigger.ardha]

-- coverage: 2.4.46 | iCausative | At causative ṇic, iṇ of motion takes gam and the informing sense is excluded.
theorem iCausative (c : Context) (s : Sense) :
    (bases c (.inRoot s) .nic = ["gam"] ↔ s = .motion) ∧
    (bases c (.inRoot s) .nic = ["i"] ↔ s = .informing) := by
  cases s <;> simp [bases, Trigger.ardha, Root.original]

end Panini.Batch.B029
