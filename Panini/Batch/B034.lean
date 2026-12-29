import Panini.Table

/-!
# Aṣṭādhyāyī 3.1.42–61 · Vedic ām and aorist substitutions

The input supplies an analyzed stem, register, lakāra and third-person
ending. The regular path covers the *kartari* luṅ vikaraṇa up through
3.1.61. It inserts cli, computes all available replacements and preserves
the surrounding frame. Order in a list carries no preference. An
independent branch generates the six cited Vedic ām constructions in
3.1.42, using supplied stem allomorphs and inflected auxiliaries.

Readings and contrasts follow the Kāśikā and its Nyāsa on these rules,
especially 3.1.46 (śliṣ), 49 (three alternatives), 53–58 (extent of
the pada restrictions), 59 (ruh) and 60–61 (ta).

* https://sa.wikisource.org/wiki/काशिकाविवरणपञ्जिका/तृतीयोऽध्यायः/प्रथमः_पादः
* https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/प्रथमः_पादः
* https://jyotisha.vedicreader.com/v/s/3.1.42
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.57.htm
* https://sanskritvidya.com/panini/3/1/61

The input already determines root homonym, gaṇa, markers, iṭ status,
meaning and pada eligibility. Only representative class members are
encoded. We exclude extra vārttika alternatives, later substitutions
(3.1.62 onward), deletion, augment, reduplication, accent, phonological
realization and cross-word sandhi. A test with a different ending checks
the local rule condition only, without asserting that the root licenses
that ending in a full derivation.
-/

namespace Panini.Batch.B034

inductive Register where
  | ordinary | vedic
  deriving Repr, DecidableEq

inductive Lakara where
  | lung | ashirling | lat
  deriving Repr, DecidableEq

/-- Third-person slots in number order for each pada. -/
inductive Ending where
  | tip | tas | jhi | ta | atam | jha
  deriving Repr, DecidableEq

def Ending.parasmai : Ending → Bool
  | .tip | .tas | .jhi => true
  | .ta | .atam | .jha => false

inductive Role where
  | agent | object | action
  deriving Repr, DecidableEq

inductive Contact where
  | embrace | adhesion
  deriving Repr, DecidableEq

/-- Ṇi-final bases, including prefixed causatives in 3.1.42.
`other` excludes the four named Vedic exceptions. -/
inductive NiBase where
  | abhyutsad | prajan | ram | pu | una | dhvan | il | ard | other
  deriving Repr, DecidableEq

/-- `plain` is restricted to the ordinary 3.1.44–45 competition.
It excludes lexically exceptional roots, including spṛś, mṛś and kṛṣ.
Its sounds are in forward order, using the short vowels of the table.
`takesIt` says whether iṭ enters in this context. Named stems distinguish
as 'throw', śās 'instruct', pad 'go', jan 'arise', budh 'understand',
the divādi puṣ and the bare gup 'protect' from gup with āya. -/
inductive Stem where
  | plain (sounds : List Sound) (takesIt : Bool)
  | ni (base : NiBase) | ci | vid
  | slis (sense : Contact) | drs
  | sri | dru | sru | dhet | svi | gup | gopaya
  | asThrow | vac | khya | lip | sic | hve
  | pus | dyut | gam | sr | sas | ar | bhid | rudh
  | jr | stambh | mruc | mluc | gruc | gluc | glunc
  | kr | mr | dr | ruh
  | pad | dip | jan | budh | pur | tay | pyay
  deriving Repr, DecidableEq

/-! ## The exceptional Vedic branch -/

/-- Final y and the reduplicated form of ci are supplied here.
The ending constrains the number of the matching auxiliary. -/
structure AmPattern where
  base : String
  lakara : Lakara
  ending : Ending

def amPattern : Stem → Option AmPattern
  | .ni .abhyutsad => some ⟨"abhyutsāday", .lung, .tip⟩
  | .ni .prajan => some ⟨"prajanay", .lung, .tip⟩
  | .ci => some ⟨"cikay", .lung, .tip⟩
  | .ni .ram => some ⟨"ramay", .lung, .tip⟩
  | .ni .pu => some ⟨"pāvay", .ashirling, .tip⟩
  | .vid => some ⟨"vid", .lung, .jhi⟩
  | _ => none

def krAux : Lakara → Ending → Option String
  | .lung, .tip => some "akaḥ"
  | .lung, .jhi => some "akran"
  | .ashirling, .tip => some "kriyāt"
  | _, _ => none

def amPhrase (s : Stem) (v : Register) (l : Lakara) (e : Ending) :
    Option (String × String) := do
  guard (v == .vedic)
  let p ← amPattern s
  guard (p.lakara == l && p.ending == e)
  let aux ← krAux l e
  pure (p.base ++ "ām", aux)

-- coverage: 3.1.42 | vedicAmAgreement | Six cited ām pairs before sandhi, with register, mood and number tests for vid and pāvay.
theorem vedicAmAgreement (v : Register) (l : Lakara) (e : Ending) :
    (amPhrase .vid v l e = some ("vidām", "akran") ↔
      v = .vedic ∧ l = .lung ∧ e = .jhi) ∧
    (amPhrase (.ni .pu) v l e = some ("pāvayām", "kriyāt") ↔
      v = .vedic ∧ l = .ashirling ∧ e = .tip) ∧
    [.ni .abhyutsad, .ni .prajan, .ci, .ni .ram].filterMap
      (fun s => amPhrase s .vedic .lung .tip) =
      [("abhyutsādayām", "akaḥ"), ("prajanayām", "akaḥ"),
       ("cikayām", "akaḥ"), ("ramayām", "akaḥ")] := by
  refine ⟨?_, ?_, ?_⟩
  · cases v <;> cases l <;> cases e <;> decide
  · cases v <;> cases l <;> cases e <;> decide
  · decide

theorem ordinaryHasNoAm (s : Stem) (l : Lakara) (e : Ending) :
    amPhrase s .ordinary l e = none := by rfl

/-! ## Competing replacements of cli -/

inductive Substitute where
  | sic | ksa | cang | ang | cin
  deriving Repr, DecidableEq

inductive Mode where
  | off | optional | obligatory
  deriving Repr, DecidableEq

/-- Optionality keeps *all* previous branches. -/
def Mode.applyTo (mode : Mode) (a : Substitute) (earlier : List Substitute) :
    List Substitute :=
  match mode with
  | .off => earlier
  | .optional => a :: earlier
  | .obligatory => [a]

theorem applyToMembership (m : Mode) (a x : Substitute) (xs : List Substitute) :
    x ∈ m.applyTo a xs ↔
      (m ≠ .off ∧ x = a) ∨ (m ≠ .obligatory ∧ x ∈ xs) := by
  cases m <;> simp [Mode.applyTo]

theorem applyToNonempty (m : Mode) (a : Substitute) {xs : List Substitute}
    (h : xs ≠ []) : m.applyTo a xs ≠ [] := by
  cases m <;> simp [Mode.applyTo, h]

/-- Test only the last two sounds. Absence of iṭ is independent. -/
def ksaTest (xs : List Sound) (takesIt : Bool) : Bool :=
  match xs.reverse with
  | last :: penultimate :: _ =>
      !takesIt && (decode .i 2).contains penultimate && (decode .«ś» 14).contains last
  | _ => false

/-- Phonological test for unlisted roots and the three lexical
interactions treated here. The remaining lexical cases bypass this test. -/
def ksaCandidate : Stem → Bool
  | .plain xs it => ksaTest xs it
  | .slis _ => ksaTest [.«ś», .l, .i, .«ṣ»] false
  | .drs => ksaTest [.d, .«ṛ», .«ś»] false
  | .ruh => ksaTest [.r, .u, .h] false
  | _ => false

def ksaBlocked : Stem → Bool
  | .slis .adhesion | .drs => true
  | _ => false

def initialReplacement (s : Stem) : Substitute :=
  if ksaCandidate s && !ksaBlocked s then .ksa else .sic

def vedicNiException : NiBase → Bool
  | .una | .dhvan | .il | .ard => true
  | _ => false

/-- Only this test is also exposed for non-agent contexts. -/
def cangMode (s : Stem) (v : Register) (role : Role) : Mode :=
  if role = .agent then
    match s with
    | .ni b => if v == .vedic && vedicNiException b then .off else .obligatory
    | .sri | .dru | .sru => .obligatory
    | .dhet | .svi => .optional
    | .gup => if v = .vedic then .optional else .off
    | _ => .off
  else .off

inductive Group where
  | pusadi | dyutadi | ldit | irit | other
  deriving Repr, DecidableEq

/-- Representative lexical metadata. Marker classes are read from
the upadeśa independently of the stripped root sounds. -/
def groupOf : Stem → Group
  | .pus | .slis _ => .pusadi
  | .dyut => .dyutadi
  | .gam => .ldit
  | .drs | .bhid | .rudh => .irit
  | _ => .other

def groupAng (g : Group) (e : Ending) : Mode :=
  match g with
  | .pusadi | .dyutadi | .ldit => if e.parasmai then .obligatory else .off
  | .irit => if e.parasmai then .optional else .off
  | .other => .off

def angMode (s : Stem) (v : Register) (e : Ending) : Mode :=
  match s with
  | .asThrow | .vac | .khya => .obligatory
  | .lip | .sic | .hve => if e.parasmai then .obligatory else .optional
  | .slis .embrace => .off
  | .sr | .sas | .ar => .obligatory
  | .jr | .stambh | .mruc | .mluc | .gruc | .gluc | .glunc | .svi =>
    if e.parasmai then .optional else .off
  | .kr | .mr | .dr | .ruh => if v = .vedic then .obligatory else .off
  | _ => groupAng (groupOf s) e

def cinMode (s : Stem) (e : Ending) : Mode :=
  match s with
  | .pad => if e = .ta then .obligatory else .off
  | .dip | .jan | .budh | .pur | .tay | .pyay =>
      if e = .ta then .optional else .off
  | _ => .off

/-- Kartari evaluation in the order of the replacement families. -/
def choices (s : Stem) (v : Register) (e : Ending) : List Substitute :=
  let first := [initialReplacement s]
  let second := (cangMode s v .agent).applyTo .cang first
  let third := (angMode s v e).applyTo .ang second
  (cinMode s e).applyTo .cin third

theorem choicesNonempty (s : Stem) (v : Register) (e : Ending) :
    choices s v e ≠ [] := by
  unfold choices
  apply applyToNonempty
  apply applyToNonempty
  apply applyToNonempty
  simp

theorem applyToNodup (m : Mode) (a : Substitute) {xs : List Substitute}
    (h : a ∉ xs) (hu : xs.Nodup) : (m.applyTo a xs).Nodup := by
  cases m <;> simp [Mode.applyTo, h, hu]

theorem choicesNodup (s : Stem) (v : Register) (e : Ending) :
    (choices s v e).Nodup := by
  have hb : initialReplacement s = .sic ∨ initialReplacement s = .ksa := by
    unfold initialReplacement
    split <;> simp
  unfold choices
  apply applyToNodup
  · rcases hb with h | h <;> simp [applyToMembership, h]
  apply applyToNodup
  · rcases hb with h | h <;> simp [applyToMembership, h]
  apply applyToNodup
  · rcases hb with h | h <;> simp [h]
  simp

/-! ## Insertion and preservation of the frame -/

inductive Intermediate where
  | cli
  deriving Repr, DecidableEq

structure Frame (α : Type) where
  stem : Stem
  infixSlot : α
  ending : Ending
  deriving Repr, DecidableEq

def insertCli (s : Stem) (l : Lakara) (e : Ending) : Option (Frame Intermediate) :=
  if l = .lung then some ⟨s, .cli, e⟩ else none

def resolve (f : Frame Intermediate) (v : Register) : List (Frame Substitute) :=
  (choices f.stem v f.ending).map fun a => ⟨f.stem, a, f.ending⟩

def derive (s : Stem) (v : Register) (l : Lakara) (e : Ending) :
    List (Frame Substitute) :=
  match insertCli s l e with
  | none => []
  | some f => resolve f v

-- coverage: 3.1.43 | insertedFrame | Only luṅ enters the cli path and every resulting frame preserves both neighbors.
theorem insertedFrame (s t : Stem) (v : Register) (l : Lakara) (e d : Ending)
    (a : Substitute) :
    (⟨t, a, d⟩ : Frame Substitute) ∈ derive s v l e ↔
      l = .lung ∧ s = t ∧ e = d ∧ a ∈ choices s v e := by
  cases l <;> simp [derive, insertCli, resolve, and_assoc, and_left_comm, and_comm]

theorem lungExactly (s : Stem) (v : Register) (l : Lakara) (e : Ending) :
    derive s v l e ≠ [] ↔ l = .lung := by
  cases l <;> simp [derive, insertCli, resolve, choicesNonempty]

/-! ## Sic, ksa and the lexical restrictions -/

theorem plainChoices (xs : List Sound) (it : Bool) (v : Register) (e : Ending) :
    choices (.plain xs it) v e = [if ksaTest xs it then .ksa else .sic] := by
  change [initialReplacement (.plain xs it)] = _
  simp [initialReplacement, ksaCandidate, ksaBlocked]

-- coverage: 3.1.44 | sicComplement | In the plain stem fragment sic is exactly the fallback when the ksa test fails.
theorem sicComplement (xs : List Sound) (it : Bool) (v : Register) (e : Ending) :
    choices (.plain xs it) v e = [.sic] ↔ ksaTest xs it = false := by
  rw [plainChoices]
  cases ksaTest xs it <;> decide

-- coverage: 3.1.45 | ksaRightEdge | Arbitrary plain stems with two final sounds require absence of iṭ, penultimate iK and final śaL.
theorem ksaRightEdge (xs : List Sound) (penult finalSound : Sound) (it : Bool)
    (v : Register) (e : Ending) :
    choices (.plain (xs ++ [penult, finalSound]) it) v e = [.ksa] ↔
      it = false ∧ (penult = .i ∨ penult = .u ∨ penult = .«ṛ» ∨ penult = .«ḷ») ∧
      (finalSound = .«ś» ∨ finalSound = .«ṣ» ∨ finalSound = .s ∨ finalSound = .h) := by
  rw [plainChoices]
  simp [ksaTest, List.reverse_append, decode_iK, «decode_śaL», and_assoc]
  simp [Decidable.or_iff_not_imp_left]

theorem ksaContrasts :
    choices (.plain [.d, .u, .h] false) .ordinary .tip = [.ksa] ∧
    choices (.plain [.d, .a, .h] false) .ordinary .tip = [.sic] ∧
    choices (.plain [.k, .u, .«ṣ»] true) .ordinary .tip = [.sic] ∧
    ksaTest [.l, .i, .p] false = false ∧
    choices .lip .ordinary .tip = [.ang] := by decide

-- coverage: 3.1.46 | slisBySense | In third singular parasmaipada, embracing takes ksa while physical adhesion takes the puṣādi aṅ.
theorem slisBySense (v : Register) :
    groupOf (.slis .embrace) = groupOf (.slis .adhesion) ∧
    choices (.slis .embrace) v .tip = [.ksa] ∧
    choices (.slis .adhesion) v .tip = [.ang] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 3.1.47 | drsExclusion | Dṛś meets the phonological test but blocks ksa, exposing both ir-it outcomes before tip.
theorem drsExclusion (v : Register) :
    ksaCandidate .drs = true ∧ initialReplacement .drs = .sic ∧
    choices .drs v .tip = [.ang, .sic] := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## Caṅ and its alternatives -/

theorem cangAgentOnly (s : Stem) (v : Register) (r : Role) (h : r ≠ .agent) :
    cangMode s v r = .off := by simp [cangMode, h]

-- coverage: 3.1.48 | agentCang | Ṇi-final stems in ordinary kartari and śri, dru, sru in either register require caṅ, excluded in other roles.
theorem agentCang (b : NiBase) (v : Register) (e : Ending) :
    choices (.ni b) .ordinary e = [.cang] ∧
    choices .sri v e = [.cang] ∧ choices .dru v e = [.cang] ∧
    choices .sru v e = [.cang] ∧
    (∀ s r, r ≠ .agent → cangMode s v r = .off) :=
  ⟨rfl, rfl, rfl, rfl, fun s r h => cangAgentOnly s v r h⟩

-- coverage: 3.1.49 | optionalCang | Dheṭ and śvi retain sic and gain caṅ, with a third alternative for śvi before parasmaipada.
theorem optionalCang (v : Register) (e : Ending) :
    choices .dhet v e = [.cang, .sic] ∧
    choices .svi v e =
      (if e.parasmai then [.ang, .cang, .sic] else [.cang, .sic]) := by
  cases e <;> exact ⟨rfl, rfl⟩

-- coverage: 3.1.50 | gupRegister | Caṅ is additional only for bare gup in Vedic kartari, excluding the āya base.
theorem gupRegister (v : Register) (e : Ending) :
    choices .gup v e = (if v = .vedic then [.cang, .sic] else [.sic]) ∧
    choices .gopaya v e = [.sic] := by
  cases v <;> exact ⟨rfl, rfl⟩

-- coverage: 3.1.51 | vedicNiBlocking | For the four named ṇi stems only Vedic usage suppresses caṅ and restores sic.
theorem vedicNiBlocking (b : NiBase) (v : Register) (e : Ending) :
    choices (.ni b) v e =
      (if v = .vedic ∧ (b = .una ∨ b = .dhvan ∨ b = .il ∨ b = .ard)
       then [.sic] else [.cang]) := by
  cases v <;> cases b <;> rfl

/-! ## Aṅ and its pada restrictions -/

-- coverage: 3.1.52 | asVacKhya | The as 'throw', vac and khyā group keeps obligatory aṅ even across the middle-ending boundary of 3.1.54.
theorem asVacKhya (v : Register) (e : Ending) :
    choices .asThrow v e = [.ang] ∧ choices .vac v e = [.ang] ∧
    choices .khya v e = [.ang] := ⟨rfl, rfl, rfl⟩

-- coverage: 3.1.53 | lipParasmai | Lip, sic and hve take only aṅ for the three third-person parasmaipada endings.
theorem lipParasmai (v : Register) (e : Ending) (h : e.parasmai = true) :
    choices .lip v e = [.ang] ∧ choices .sic v e = [.ang] ∧
    choices .hve v e = [.ang] := by
  cases e <;> first | exact ⟨rfl, rfl, rfl⟩ | contradiction

-- coverage: 3.1.54 | lipAtmane | In the middle, sic remains an alternative only in the lip group of the two preceding lists.
theorem lipAtmane (v : Register) (e : Ending) (h : e.parasmai = false) :
    choices .lip v e = [.ang, .sic] ∧ choices .sic v e = [.ang, .sic] ∧
    choices .hve v e = [.ang, .sic] ∧ choices .asThrow v e = [.ang] := by
  cases e <;> first | exact ⟨rfl, rfl, rfl, rfl⟩ | contradiction

-- coverage: 3.1.55 | pusDyutGam | Third-person ending switch on representatives of divādi puṣādi, dyutādi and ḷ-it.
theorem pusDyutGam (v : Register) (e : Ending) :
    [Stem.pus, .dyut, .gam].map (fun s => choices s v e) =
      List.replicate 3 (if e.parasmai then [.ang] else [.sic]) := by
  cases e <;> rfl

-- coverage: 3.1.56 | srSasAr | The sṛ, śās and ṛ reading retains obligatory aṅ without inheriting the preceding pada condition.
theorem srSasAr (v : Register) (e : Ending) :
    choices .sr v e = [.ang] ∧ choices .sas v e = [.ang] ∧
    choices .ar v e = [.ang] := ⟨rfl, rfl, rfl⟩

-- coverage: 3.1.57 | iritAlternatives | Dṛś, bhid and rudh add aṅ alongside sic only before parasmaipada endings.
theorem iritAlternatives (v : Register) (e : Ending) :
    [Stem.drs, .bhid, .rudh].map (fun s => choices s v e) =
      List.replicate 3 (if e.parasmai then [.ang, .sic] else [.sic]) := by
  cases e <;> rfl

-- coverage: 3.1.58 | extendedAlternatives | All eight named roots in third-person parasmaipada, with śvi retaining the optional caṅ of 3.1.49.
theorem extendedAlternatives (v : Register) (e : Ending) (h : e.parasmai = true) :
    [Stem.jr, .stambh, .mruc, .mluc, .gruc, .gluc, .glunc, .svi].map
      (fun s => choices s v e) =
      List.replicate 7 [.ang, .sic] ++ [[.ang, .cang, .sic]] := by
  cases e <;> first | rfl | contradiction

-- coverage: 3.1.59 | vedicAng | Vedic kṛ, mṛ, dṛ and ruh take aṅ, replacing the ordinary sic of the first three and ksa of ruh.
theorem vedicAng (e : Ending) :
    [Stem.kr, .mr, .dr, .ruh].map (fun s => choices s .vedic e) =
      List.replicate 4 [.ang] ∧
    [Stem.kr, .mr, .dr, .ruh].map (fun s => choices s .ordinary e) =
      [[.sic], [.sic], [.sic], [.ksa]] := ⟨rfl, rfl⟩

/-! ## Ciṇ before the middle singular -/

-- coverage: 3.1.60 | padBeforeTa | Pad 'go' takes obligatory ciṇ exactly before the third singular middle ta among the six endings.
theorem padBeforeTa (v : Register) (e : Ending) :
    choices .pad v e = (if e = .ta then [.cin] else [.sic]) := by
  cases e <;> rfl

-- coverage: 3.1.61 | optionalCin | The six named kartari roots retain sic and gain ciṇ only before middle singular ta.
theorem optionalCin (v : Register) (e : Ending) :
    [Stem.dip, .jan, .budh, .pur, .tay, .pyay].map (fun s => choices s v e) =
      List.replicate 6 (if e = .ta then [.cin, .sic] else [.sic]) := by
  cases e <;> rfl

/-! ## Interaction across the three replacement families -/

/-- The ciṇ list has no competing caṅ or aṅ entry in our lexicon.
Śvi is the only shared lexical entry of the latter two families. -/
theorem competingModes (s : Stem) (v : Register) (e : Ending) :
    (cinMode s e = .off ∨
      (angMode s v e = .off ∧ cangMode s v .agent = .off)) ∧
    (s = .svi ∨ cangMode s v .agent = .off ∨ angMode s v e = .off) := by
  cases s <;> constructor
  all_goals
    first
    | exact Or.inl rfl
    | exact Or.inr ⟨rfl, rfl⟩
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)

/-- Together with nodup and optionalCang, this classifies the unique
source of three distinct alternatives, for both registers. -/
theorem threeChoicesIff (s : Stem) (v : Register) (e : Ending) :
    3 ≤ (choices s v e).length ↔ s = .svi ∧ e.parasmai = true := by
  by_cases hs : s = .svi
  · subst s
    rw [(optionalCang v e).2]
    cases e <;> decide
  · simp only [hs, false_and, iff_false]
    obtain ⟨hc, ha⟩ := competingModes s v e
    unfold choices
    rcases hc with hc | ⟨h₁, h₂⟩
    · rcases ha.resolve_left hs with h₁ | h₂
      · rw [hc, h₁]
        cases angMode s v e <;> simp [Mode.applyTo]
      · rw [hc, h₂]
        cases cangMode s v .agent <;> simp [Mode.applyTo]
    · rw [h₁, h₂]
      cases cinMode s e <;> simp [Mode.applyTo]

end Panini.Batch.B034
